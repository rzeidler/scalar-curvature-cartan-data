module
public import CartanDetection.Lib.TwistedWeylLinear
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import CartanDetection.Lib.WeightTransgression

/-! Volume forms for the twisted Weyl map: the bi-invariant volume form of `G`, a
nowhere vanishing top form on `G/T_K × T_K` descended from a left-invariant form on `G × T_K`,
and the Jacobian identity `Ψ^* vol_G = det (1 - Ad(t) dσ pr_𝔪) · vol_N`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module Bundle
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
namespace CartanDetection

/-! ### Left-invariant forms on a general Lie group -/

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (K : Type*) [Group K] [TopologicalSpace K]
  [ChartedSpace H K] [LieGroup I ∞ K]

/-- Left translation of a tangent vector to the identity. -/
def leftLog (g : K) : TangentSpace I g →L[ℝ] E := mfderiv I I (fun h : K => g⁻¹ * h) g

/-- The differential of left translation at the identity. -/
def leftExp (g : K) : E →L[ℝ] TangentSpace I g := mfderiv I I (fun h : K => g * h) 1

theorem leftLog_leftExp (g : K) (u : E) : leftLog I K g (leftExp I K g u) = u := by
  have hl : ContMDiff I I ∞ (fun h : K => g⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have hr : ContMDiff I I ∞ (fun h : K => g * h) := contMDiff_const.mul contMDiff_id
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I)
    (g := fun h : K => g⁻¹ * h) (f := fun h : K => g * h) 1
    (hl.mdifferentiable (by simp) _) (hr.mdifferentiable (by simp) _) (mul_one g) u
  have he : (fun h : K => g⁻¹ * h) ∘ (fun h : K => g * h) = id := by
    funext h; simp
  rw [he, mfderiv_id] at h
  exact h.symm

/-- The left-invariant form with a given value at the identity. -/
def linvForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (β : E [⋀^Fin k]→L[ℝ] F) : RoughForm I K F k :=
  fun g => β.compContinuousLinearMap (leftLog I K g)

theorem linvForm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (β : E [⋀^Fin k]→L[ℝ] F) (g : K) (v : Fin k → TangentSpace I g) :
    linvForm I K β g v = β (fun i => leftLog I K g (v i)) := rfl

theorem linvForm_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (β : E [⋀^Fin k]→L[ℝ] F) : IsSmoothForm I ∞ (linvForm I K β) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  have hf : ContMDiffAt (I.prod I) I ∞ (Function.uncurry fun (y h : K) => y⁻¹ * h) (x₀, id x₀) :=
    ((contMDiff_fst.inv).mul contMDiff_snd).contMDiffAt
  have hA := ContMDiffAt.mfderiv (m := ∞) (fun (y h : K) => y⁻¹ * h) id hf contMDiffAt_id
    (by simp)
  have hG : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => β fun i =>
      inTangentCoordinates I I id (fun y : K => y⁻¹ * id y)
        (fun y => mfderiv I I (fun h : K => y⁻¹ * h) (id y)) x₀ y (v i)) x₀ := by
    apply β.toContinuousMultilinearMap.contDiff.comp_contMDiffAt
    rw [contMDiffAt_pi_module_iff]
    intro i
    exact (ContinuousLinearMap.apply ℝ E (v i)).contDiff.comp_contMDiffAt hA
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
  have h1 : (fun y : K => y⁻¹ * id y) y ∈ (chartAt H ((fun y : K => y⁻¹ * id y) x₀)).source := by
    simp
  change β (fun i => mfderiv I I (fun h : K => y⁻¹ * h) y
    ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y (v i))) = _
  congr 1
  funext i
  rw [inTangentCoordinates_eq id _ _ hy h1]
  have aux (a b : K) (ha : a = 1) (hb : b = 1) (w : E) :
      (tangentBundleCore I K).coordChange (achart H a) (achart H b) a w = w := by
    subst ha hb
    exact (tangentBundleCore I K).coordChange_self _ _ (mem_chart_source H _) w
  refine Eq.trans ?_ (aux (y⁻¹ * y) (x₀⁻¹ * x₀) (inv_mul_cancel y) (inv_mul_cancel x₀)
    (mfderiv I I (fun h : K => y⁻¹ * h) y
      ((tangentBundleCore I K).coordChange (achart H x₀) (achart H y) y (v i)))).symm
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  rfl

end General

/-! ### The volume forms -/

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IT" => model (WeylBlock.torusModel P)
local notation "IGT" => groupTorusModel P
local notation "JN" => flagTorusModel P
local notation "GT" => P.group.G × TK P

/-- A fixed volume element of the Lie algebra. -/
def volAlt : P.group.E [⋀^Fin P.group.dim]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap (Module.finBasis ℝ P.group.E).det

theorem volAlt_eq (v : Fin P.group.dim → P.group.E) :
    volAlt P v = (Module.finBasis ℝ P.group.E).det v :=
  congrFun (AlternatingMap.coe_toContinuousAlternatingMap _) v

theorem volAlt_basis : volAlt P (Module.finBasis ℝ P.group.E) = 1 :=
  (volAlt_eq P _).trans (Module.finBasis ℝ P.group.E).det_self

theorem volAlt_map (A : P.group.E →L[ℝ] P.group.E) (v : Fin P.group.dim → P.group.E) :
    volAlt P (fun i => A (v i)) = A.det * volAlt P v :=
  (volAlt_eq P _).trans (((Module.finBasis ℝ P.group.E).det_comp A.toLinearMap v).trans
    (congrArg (fun z => A.det * z) (volAlt_eq P v).symm))

/-- The bi-invariant volume form of `G`. -/
def volG : RoughForm IG P.group.G ℝ P.group.dim := leftInvariantForm P.group (volAlt P)

theorem volG_apply (g : P.group.G) (v : Fin P.group.dim → TangentSpace IG g) :
    volG P g v = volAlt P (fun i => toIdentity P g (v i)) := rfl

theorem volG_smooth : IsSmoothForm IG ∞ (volG P) := leftInvariantForm_smooth _ _

theorem volG_ne_zero (g : P.group.G) : volG P g ≠ 0 := by
  intro h
  have h1 := volG_apply P g (fun i => leftT P g (Module.finBasis ℝ P.group.E i))
  rw [h] at h1
  simp only [toIdentity_left] at h1
  rw [volAlt_basis] at h1
  exact zero_ne_one h1

/-- The linear map `(a, b) ↦ pr_𝔪 a + b` from `𝔤 × 𝔱` to `𝔤`. -/
def srcMap : (P.group.E × WeylBlock.torusModel P) →L[ℝ] P.group.E :=
  (prM P).comp (ContinuousLinearMap.fst ℝ P.group.E (WeylBlock.torusModel P)) +
    (torusIncl P).comp (ContinuousLinearMap.snd ℝ P.group.E (WeylBlock.torusModel P))

theorem srcMap_apply (a : P.group.E) (b : WeylBlock.torusModel P) :
    srcMap P (a, b) = prM P a + torusIncl P b := rfl

theorem torusIncl_mem (b : WeylBlock.torusModel P) : torusIncl P b ∈ torusLie P := by
  rw [torusLie_eq_range]
  exact ⟨b, rfl⟩

theorem srcMap_surjective : Function.Surjective (srcMap P) := by
  intro v
  have h := prT_mem P v
  rw [torusLie_eq_range] at h
  obtain ⟨b, hb⟩ := h
  refine ⟨(v, b), ?_⟩
  rw [srcMap_apply]
  exact (congrArg (fun z => prM P v + z) hb).trans ((add_comm _ _).trans (prT_add_prM P v))

/-- The value at the identity of the left-invariant form on `G × T_K`. -/
def srcAlt : (P.group.E × WeylBlock.torusModel P) [⋀^Fin P.group.dim]→L[ℝ] ℝ :=
  (volAlt P).compContinuousLinearMap (srcMap P)

/-- The left-invariant top form on `G × T_K` which descends to `G/T_K × T_K`. -/
def srcForm : RoughForm IGT GT ℝ P.group.dim := linvForm IGT GT (srcAlt P)

theorem srcForm_smooth : IsSmoothForm IGT ∞ (srcForm P) := linvForm_smooth IGT GT _

theorem srcForm_apply (x : GT) (V : Fin P.group.dim → TangentSpace IGT x) :
    srcForm P x V = volAlt P (fun i => srcMap P (leftLog IGT GT x (V i))) := rfl

theorem srcForm_ne_zero (x : GT) : srcForm P x ≠ 0 := by
  intro h
  choose c hc using fun i => srcMap_surjective P (Module.finBasis ℝ P.group.E i)
  have h1 := srcForm_apply P x (fun i => leftExp IGT GT x (c i))
  rw [h] at h1
  simp only [leftLog_leftExp, hc] at h1
  rw [volAlt_basis] at h1
  exact zero_ne_one h1

theorem leftLog_prod (x : GT) (V : TangentSpace IGT x) :
    leftLog IGT GT x V = (toIdentity P x.1 V.1, leftLog IT (TK P) x.2 V.2) := by
  have hl1 : ContMDiff IG IG ∞ (fun h : P.group.G => x.1⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have hl2 : ContMDiff IT IT ∞ (fun h : TK P => x.2⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have h := mfderiv_prodMap (hl1.mdifferentiable (by simp) x.1) (hl2.mdifferentiable (by simp) x.2)
  exact DFunLike.congr_fun h V

theorem mfderiv_flagProj (x : GT) (V : TangentSpace IGT x) :
    (mfderiv IGT JN (flagProj P) x V : FlagManifold.E P × WeylBlock.torusModel P) =
      ((mfderiv IG (model (FlagManifold.E P)) (QuotientGroup.mk : P.group.G → Flag P) x.1 V.1 :
        FlagManifold.E P), (V.2 : WeylBlock.torusModel P)) := by
  have hmk : MDifferentiableAt IG (model (FlagManifold.E P))
      (QuotientGroup.mk : P.group.G → Flag P) x.1 := (mk_smooth P).mdifferentiable (by simp) x.1
  have hid : MDifferentiableAt IT IT (id : TK P → TK P) x.2 := mdifferentiableAt_id
  have h := mfderiv_prodMap (p := x) hmk hid
  have h2 := DFunLike.congr_fun h V
  rw [mfderiv_id] at h2
  exact h2

set_option maxHeartbeats 800000 in
theorem srcForm_isBasic : RoughForm.IsBasic (I := IGT) JN (flagProj P) (srcForm P) := by
  rw [RoughForm.isBasic_iff]
  rintro ⟨g, t⟩ ⟨h, t'⟩ hxy v w hvw
  have ht : t = t' := congrArg Prod.snd hxy
  subst ht
  have hgh : (QuotientGroup.mk g : Flag P) = QuotientGroup.mk h := congrArg Prod.fst hxy
  have hs : g⁻¹ * h ∈ isotropyTorus P := QuotientGroup.eq.mp hgh
  have hh : h = g * ((⟨g⁻¹ * h, hs⟩ : TK P) : P.group.G) := by simp
  generalize (⟨g⁻¹ * h, hs⟩ : TK P) = s at hh
  subst hh
  rw [srcForm_apply, srcForm_apply]
  have key : ∀ i, srcMap P (leftLog IGT GT (g, t) (v i)) =
      adMap P s (srcMap P (leftLog IGT GT (g * (s : P.group.G), t) (w i))) := by
    intro i
    rw [leftLog_prod, leftLog_prod, srcMap_apply, srcMap_apply, map_add,
      adMap_torusLie P s _ (torusIncl_mem P _)]
    have h1 : (mfderiv IGT JN (flagProj P) (g, t) (v i) :
        FlagManifold.E P × WeylBlock.torusModel P) =
        mfderiv IGT JN (flagProj P) (g * (s : P.group.G), t) (w i) := hvw i
    rw [mfderiv_flagProj, mfderiv_flagProj] at h1
    have ha := congrArg Prod.fst h1
    have hb' := congrArg Prod.snd h1
    have hb : ((v i).2 : WeylBlock.torusModel P) = (w i).2 := hb'
    have e1 : prM P (toIdentity P g (v i).1) =
        adMap P s (prM P (toIdentity P (g * (s : P.group.G)) (w i).1)) := by
      apply prM_eq_adMap_prM
      rw [← flagD_eq_zero_iff P g, map_sub, sub_eq_zero]
      exact ((mfderiv_mk_eq P g _).symm.trans ha).trans
        ((mfderiv_mk_eq P (g * s) _).trans (flagD_mul_torus P g s _))
    have e2 : torusIncl P (leftLog IT (TK P) t (v i).2) =
        torusIncl P (leftLog IT (TK P) t (w i).2) :=
      congrArg (fun z => torusIncl P (leftLog IT (TK P) t z)) hb
    exact congrArg₂ (fun a b : P.group.E => a + b) e1 e2
  have hfun : (fun i => srcMap P (leftLog IGT GT (g, t) (v i))) =
      fun i => adMap P s (srcMap P (leftLog IGT GT (g * (s : P.group.G), t) (w i))) :=
    funext key
  rw [hfun, volAlt_map, adMap_eq, det_adG, one_mul]

/-- The nowhere vanishing top form on `G/T_K × T_K`. -/
def volN : RoughForm JN (Flag P × TK P) ℝ P.group.dim :=
  RoughForm.descendedForm IGT JN (flagProj P) (srcForm P)

theorem mpullback_volN : mpullback IGT JN (flagProj P) (volN P) = srcForm P :=
  (srcForm_isBasic P).mpullback_descendedForm fun x =>
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      ((flagProj_submersion P).surjective_mfderiv (by simp) x)

theorem volN_smooth : IsSmoothForm JN ∞ (volN P) :=
  ((flagProj_submersion P).isSmoothForm_mpullback_iff (flagProj_surjective P) (by simp)).mp (by
    rw [mpullback_volN]
    exact srcForm_smooth P)

theorem volN_ne_zero (x : Flag P × TK P) : volN P x ≠ 0 := by
  obtain ⟨y, rfl⟩ := flagProj_surjective P x
  intro h
  apply srcForm_ne_zero P y
  rw [← mpullback_volN]
  ext V
  rw [mpullback_apply, h]
  rfl

/-! ### The Jacobian of the twisted Weyl map -/

/-- The twisted Weyl map lifted to `G × T_K`. -/
def liftWeyl (x : GT) : P.group.G := x.1 * (x.2 : P.group.G) * (P.sigma x.1)⁻¹

theorem liftWeyl_eq : (twistedWeylMap P).val ∘ flagProj P = liftWeyl P :=
  funext fun x => (twistedWeylMap P).prop x.1 x.2

theorem liftWeyl_smooth : ContMDiff IGT IG ∞ (liftWeyl P) :=
  (contMDiff_fst.mul ((WeylBlock.torusData P).contMDiff_subtypeVal.comp contMDiff_snd)).mul
    (P.sigmaSmooth.comp contMDiff_fst).inv

/-- The local model of the twisted Weyl map at the identity: `(a, s) ↦ a s (t σ(a) t⁻¹)⁻¹`. -/
def weylSlice (t : TK P) (y : GT) : P.group.G :=
  y.1 * (y.2 : P.group.G) * (WeylBlock.twist P t y.1)⁻¹

theorem weylSlice_smooth (t : TK P) : ContMDiff IGT IG ∞ (weylSlice P t) :=
  (contMDiff_fst.mul ((WeylBlock.torusData P).contMDiff_subtypeVal.comp contMDiff_snd)).mul
    ((WeylBlock.twist P t).contMDiff_toFun.comp contMDiff_fst).inv

theorem weylSlice_one (t : TK P) : weylSlice P t 1 = 1 := by
  change (1 : P.group.G) * ((1 : TK P) : P.group.G) * (WeylBlock.twist P t 1)⁻¹ = 1
  rw [map_one]
  simp

theorem mfderiv_weylSlice (t : TK P) (z : P.group.E × WeylBlock.torusModel P) :
    (mfderiv IGT IG (weylSlice P t) (1 : GT) z : P.group.E) =
      z.1 - WeylBlock.A P t z.1 + torusIncl P z.2 := by
  have h := mfderiv_prod_eq_add_apply (I := IG) (I' := IT) (I'' := IG) (f := weylSlice P t)
    (p := (1 : GT)) (v := z) ((weylSlice_smooth P t).mdifferentiable (by simp) _)
  have e1 : (fun a : P.group.G => weylSlice P t (a, (1 : GT).2)) =
      fun g : P.group.G => g * (WeylBlock.twist P t g)⁻¹ := by
    funext a
    change a * ((1 : TK P) : P.group.G) * (WeylBlock.twist P t a)⁻¹ = _
    simp
  have e2 : (fun s : TK P => weylSlice P t ((1 : GT).1, s)) = (isotropyTorus P).subtype := by
    funext s
    change (1 : P.group.G) * (s : P.group.G) * (WeylBlock.twist P t 1)⁻¹ = _
    rw [map_one]
    simp
  rw [e1, e2] at h
  exact h.trans (congrArg₂ (fun a b : P.group.E => a + b)
    (WeylBlock.derivative_slice P t z.1) rfl)

theorem liftWeyl_factor (x y : GT) :
    (liftWeyl P x)⁻¹ * liftWeyl P y =
      (P.sigma x.1 * (x.2 : P.group.G)⁻¹) * weylSlice P x.2 (x⁻¹ * y) *
        (P.sigma x.1 * (x.2 : P.group.G)⁻¹)⁻¹ := by
  obtain ⟨g, t⟩ := x
  obtain ⟨g', t'⟩ := y
  have hc : (t : P.group.G)⁻¹ * (t' : P.group.G) * (t : P.group.G) = t' := by
    rw [mul_assoc, (isotropyTorus_comm P t' t).eq, inv_mul_cancel_left]
  change (g * (t : P.group.G) * (P.sigma g)⁻¹)⁻¹ * (g' * (t' : P.group.G) * (P.sigma g')⁻¹) =
    (P.sigma g * (t : P.group.G)⁻¹) * ((g⁻¹ * g') * ((t : P.group.G)⁻¹ * (t' : P.group.G)) *
      ((t : P.group.G) * P.sigma (g⁻¹ * g') * (t : P.group.G)⁻¹)⁻¹) *
        (P.sigma g * (t : P.group.G)⁻¹)⁻¹
  rw [map_mul, map_inv]
  have e : (P.sigma g * (t : P.group.G)⁻¹) * ((g⁻¹ * g') * ((t : P.group.G)⁻¹ * (t' : P.group.G)) *
      ((t : P.group.G) * ((P.sigma g)⁻¹ * P.sigma g') * (t : P.group.G)⁻¹)⁻¹) *
        (P.sigma g * (t : P.group.G)⁻¹)⁻¹ =
      P.sigma g * (t : P.group.G)⁻¹ * g⁻¹ * g' *
        ((t : P.group.G)⁻¹ * (t' : P.group.G) * (t : P.group.G)) * (P.sigma g')⁻¹ := by group
  rw [e, hc]
  group

theorem toIdentity_mfderiv_liftWeyl (x : GT) (V : TangentSpace IGT x) :
    toIdentity P (liftWeyl P x) (mfderiv IGT IG (liftWeyl P) x V) =
      adG P.group (P.sigma x.1 * (x.2 : P.group.G)⁻¹)
        (mfderiv IGT IG (weylSlice P x.2) (1 : GT) (leftLog IGT GT x V)) := by
  have hl : ContMDiff IG IG ∞ (fun z : P.group.G => (liftWeyl P x)⁻¹ * z) :=
    contMDiff_const.mul contMDiff_id
  have hL : ContMDiff IGT IGT ∞ (fun y : GT => x⁻¹ * y) := contMDiff_const.mul contMDiff_id
  have h1 := mfderiv_comp_apply_of_eq (I := IGT) (I' := IG) (I'' := IG)
    (g := fun z : P.group.G => (liftWeyl P x)⁻¹ * z) (f := liftWeyl P) x
    (hl.mdifferentiable (by simp) _) ((liftWeyl_smooth P).mdifferentiable (by simp) _) rfl V
  have hsl : ContMDiff IGT IG ∞ (weylSlice P x.2 ∘ fun y : GT => x⁻¹ * y) :=
    (weylSlice_smooth P x.2).comp hL
  have hbase : (weylSlice P x.2 ∘ fun y : GT => x⁻¹ * y) x = 1 := by
    change weylSlice P x.2 (x⁻¹ * x) = 1
    rw [inv_mul_cancel, weylSlice_one]
  have h2 := mfderiv_comp_apply_of_eq (I := IGT) (I' := IG) (I'' := IG)
    (g := fun z : P.group.G => (P.sigma x.1 * (x.2 : P.group.G)⁻¹) * z *
      (P.sigma x.1 * (x.2 : P.group.G)⁻¹)⁻¹)
    (f := weylSlice P x.2 ∘ fun y : GT => x⁻¹ * y) x
    ((conj_smooth P.group _).mdifferentiable (by simp) _) (hsl.mdifferentiable (by simp) _)
    hbase V
  have h3 := mfderiv_comp_apply_of_eq (I := IGT) (I' := IGT) (I'' := IG)
    (g := weylSlice P x.2) (f := fun y : GT => x⁻¹ * y) x
    ((weylSlice_smooth P x.2).mdifferentiable (by simp) _) (hL.mdifferentiable (by simp) _)
    (inv_mul_cancel x) V
  have he : (fun z : P.group.G => (liftWeyl P x)⁻¹ * z) ∘ liftWeyl P =
      (fun z : P.group.G => (P.sigma x.1 * (x.2 : P.group.G)⁻¹) * z *
        (P.sigma x.1 * (x.2 : P.group.G)⁻¹)⁻¹) ∘ (weylSlice P x.2 ∘ fun y : GT => x⁻¹ * y) :=
    funext fun y => liftWeyl_factor P x y
  rw [he] at h1
  exact h1.symm.trans (h2.trans (congrArg (adG P.group _) h3))

theorem weylSlice_linear (t : TK P) (z : P.group.E × WeylBlock.torusModel P) :
    z.1 - WeylBlock.A P t z.1 + torusIncl P z.2 =
      (1 - twistC P t) (srcMap P z) := by
  have hA : WeylBlock.A P t (prT P z.1) = prT P z.1 :=
    sub_eq_zero.mp (WeylBlock.torus_fixed P t (prT_mem P z.1))
  have h1 : prM P (srcMap P z) = prM P z.1 := by
    change prM P (prM P z.1 + torusIncl P z.2) = _
    rw [map_add, prM_apply (P := P) (torusIncl P z.2), prT_of_mem P _ (torusIncl_mem P z.2),
      sub_self, add_zero, prM_apply (P := P) (prM P z.1), prT_normal P _ (prM_mem P z.1), sub_zero]
  change _ = srcMap P z - WeylBlock.A P t (prM P (srcMap P z))
  rw [h1]
  change _ = prM P z.1 + torusIncl P z.2 - WeylBlock.A P t (prM P z.1)
  have h2 : WeylBlock.A P t z.1 = prT P z.1 + WeylBlock.A P t (prM P z.1) := by
    conv_lhs => rw [← prT_add_prM P z.1]
    rw [map_add, hA]
  rw [h2]
  have h3 := prT_add_prM P z.1
  rw [prM_apply] at h3 ⊢
  abel

/-- The Jacobian identity on `G × T_K`. -/
theorem mpullback_liftWeyl (x : GT) :
    mpullback IGT IG (liftWeyl P) (volG P) x = (1 - twistC P x.2).det • srcForm P x := by
  ext V
  rw [mpullback_apply, volG_apply, ContinuousAlternatingMap.smul_apply, srcForm_apply]
  have hfun : (fun i => toIdentity P (liftWeyl P x) (mfderiv IGT IG (liftWeyl P) x (V i))) =
      fun i => adG P.group (P.sigma x.1 * (x.2 : P.group.G)⁻¹)
        ((1 - twistC P x.2) (srcMap P (leftLog IGT GT x (V i)))) := by
    funext i
    rw [toIdentity_mfderiv_liftWeyl, mfderiv_weylSlice, weylSlice_linear]
  rw [hfun, volAlt_map, det_adG, one_mul, volAlt_map]
  rfl

/-- The Jacobian function `D(t) = det (1 - Ad(t) dσ pr_𝔪)`. -/
def weylJac (x : Flag P × TK P) : ℝ := (1 - twistC P x.2).det

theorem weylJac_nonneg (x : Flag P × TK P) : 0 ≤ weylJac P x := twistDet_nonneg P x.2

/-- **The Jacobian identity**: `Ψ^* vol_G = D · vol_N`. -/
theorem mpullback_twistedWeyl_volG :
    mpullback JN IG (twistedWeylMap P).val (volG P) = fun x => weylJac P x • volN P x := by
  apply mpullback_injective_of_surjective (I := IGT) (I' := JN) (flagProj_surjective P)
    ((flagProj_submersion P).surjective_mfderiv (by simp))
  rw [← mpullback_comp ((flagProj_smooth P).mdifferentiable (by simp))
    ((twistedWeyl_smooth P).mdifferentiable (by simp)), liftWeyl_eq]
  funext x
  refine (mpullback_liftWeyl P x).trans ?_
  ext V
  have e1 := mpullback_apply (I := IGT) (I' := JN) (flagProj P) (volN P) x V
  have e2 := mpullback_apply (I := IGT) (I' := JN) (flagProj P)
    (fun x => weylJac P x • volN P x) x V
  have e3 := DFunLike.congr_fun (congrFun (mpullback_volN P) x) V
  refine Eq.trans ?_ e2.symm
  exact congrArg (fun z : ℝ => (1 - twistC P x.2).det • z) (e3.symm.trans e1)

end CartanDetection
