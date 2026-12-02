module
public import CartanDetection.Lib.FlagConnection
public import CartanDetection.Lib.LeftInvariantLog
public import CartanDetection.Lib.FormAlgebraExtras
public import CartanDetection.Lib.ProjectionTransgression
public import CartanDetection.Lib.TransgressionOdd
public import CartanDetection.Lib.RepDifferential

/-! The transgression of the conjugation family `κ(gT,t) = g t g⁻¹` with respect to the canonical
connection. Everything is verified after pulling back along `G × T_K → G/T_K × T_K`, in the
frame `ρ(g)`, where the gauge transformation is `ρ(t)` and all forms take values in the
commuting family `dρ(Lie T_K)`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

/-! ### Injectivity of pullback on the total ring -/

section Injective
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (f : M' → M) (hf : ContMDiff I' I ∞ f)

theorem pullAlg_apply_hom (j k : ℕ) (φ : SmoothForm I M (V →L[ℂ] V) j) :
    (pullAlg f hf (hom j φ)) k = SmoothForm.mpullback f hf ((hom j φ) k) := by
  classical
  rw [pullAlg_hom]
  by_cases h : j = k
  · subst h
    exact (DirectSum.of_eq_same (β := EndForms I' M' V) j _).trans
      (congrArg _ (DirectSum.of_eq_same (β := EndForms I M V) j φ).symm)
  · have h' : k ≠ j := fun e => h e.symm
    exact (DirectSum.of_eq_of_ne (β := EndForms I' M' V) j k _ h').trans (by
      rw [show (hom j φ) k = 0 from DirectSum.of_eq_of_ne (β := EndForms I M V) j k φ h']
      exact (LinearMap.map_zero (SmoothForm.mpullback (F := V →L[ℂ] V) (k := k) f hf)).symm)

theorem pullAlg_apply (a : FormAlg I M V) (k : ℕ) :
    (pullAlg f hf a) k = SmoothForm.mpullback f hf (a k) := by
  induction a using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
    exact (LinearMap.map_zero (SmoothForm.mpullback (F := V →L[ℂ] V) (k := k) f hf)).symm
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, ha, hb]
    exact (LinearMap.map_add (SmoothForm.mpullback (F := V →L[ℂ] V) (k := k) f hf) _ _).symm
  | of j φ => exact pullAlg_apply_hom f hf j k φ

theorem pullAlg_injective (hsurj : Function.Surjective f)
    (hdf : ∀ x, Function.Surjective (mfderiv I' I f x)) :
    Function.Injective (pullAlg (V := V) f hf) := by
  intro a b h
  refine DirectSum.ext_iff.mpr fun k => ?_
  have hk := congrArg (fun z => z k) h
  simp only [pullAlg_apply] at hk
  exact SmoothForm.mpullback_injective_of_surjective hf hsurj hdf hk

theorem pullAlg_gauge (g gi w : FormAlg I M V) :
    pullAlg f hf (GradedDifferential.gauge dAlg g gi w) =
      GradedDifferential.gauge dAlg (pullAlg f hf g) (pullAlg f hf gi) (pullAlg f hf w) := by
  rw [GradedDifferential.gauge, GradedDifferential.gauge, map_add, map_mul, map_mul, map_mul,
    pullAlg_dAlg]

theorem pullAlg_curv (w : FormAlg I M V) :
    pullAlg f hf (GradedDifferential.curv dAlg w) =
      GradedDifferential.curv dAlg (pullAlg f hf w) := by
  rw [GradedDifferential.curv, GradedDifferential.curv, map_add, map_mul, pullAlg_dAlg]

end Injective

/-- Conjugation commutes with powers. -/
theorem conj_pow {R : Type*} [Ring R] {r ri : R} (h : ri * r = 1) (F : R) (k : ℕ) :
    (r * F * ri) ^ k * r = r * F ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ']
    calc r * F * ri * (r * F ^ k) = r * F * (ri * r) * F ^ k := by noncomm_ring
      _ = r * (F * F ^ k) := by rw [h]; noncomm_ring

theorem comm_of_eq {R : Type*} [Mul R] {a b a' b' : R} (ha : a = a') (hb : b = b')
    (h : a' * b' = b' * a') : a * b = b * a := by
  subst ha hb
  exact h

theorem conj_mul {R : Type*} [Ring R] {r ri : R} (h : ri * r = 1) (x y : R) :
    r * x * ri * (r * y * ri) = r * (x * y) * ri := by
  calc r * x * ri * (r * y * ri) = r * x * (ri * r) * y * ri := by simp only [mul_assoc]
    _ = r * (x * y) * ri := by rw [h]; simp only [mul_one, mul_assoc]

theorem conj_pow' {R : Type*} [Ring R] {r ri : R} (h : ri * r = 1) (h' : r * ri = 1) (F : R)
    (k : ℕ) : (r * F * ri) ^ k = r * F ^ k * ri := by
  calc (r * F * ri) ^ k = (r * F * ri) ^ k * (r * ri) := by rw [h', mul_one]
    _ = r * F ^ k * ri := by rw [← mul_assoc, conj_pow h]

/-- An odd closed element anticommuting with the connection is parallel and commutes with the
curvature. -/
theorem parallel_of_anticomm {R : Type*} [Ring R] {ε : R →+* R} {D : R →+ R}
    (h : GradedDifferential.IsGradedDerivation ε D) {om b : R} (ho : ε om = -om) (hb : ε b = -b)
    (hDb : D b = 0) (hob : om * b + b * om = 0) :
    D b + om * b + b * om = 0 ∧
      b * GradedDifferential.curv D om = GradedDifferential.curv D om * b := by
  refine ⟨by rw [hDb, zero_add, hob], ?_⟩
  have h1 := congrArg D hob
  rw [map_add, h.leibniz, h.leibniz, hDb, ho, hb, map_zero] at h1
  have h2 : D om * b = b * D om := by
    have : D om * b - b * D om = 0 := by rw [← h1]; noncomm_ring
    exact sub_eq_zero.mp this
  have h3 : b * om = -(om * b) := eq_neg_of_add_eq_zero_right hob
  rw [GradedDifferential.curv, mul_add, add_mul, h2]
  congr 1
  rw [← mul_assoc, h3, neg_mul, mul_assoc, h3, mul_neg, neg_neg, mul_assoc]

theorem gaugeElt_mul_dAlg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (γ γi : EndMap I M V) :
    gaugeElt γi * dAlg (gaugeElt γ) = conn (logDerivative γ γi) := by
  change hom 0 (SmoothForm.ofFunction γi) * dAlg (hom 0 (SmoothForm.ofFunction γ)) =
    hom 1 (logDerivative γ γi)
  rw [logDerivative, hom_cast, dAlg_hom, hom_mul_hom]

variable {X : SymmetricSpace} (P : Presentation X) (ρ : UnitaryRep P.group)

local notation "IG" => model P.group.E
local notation "IF" => model (FlagManifold.E P)
local notation "IT" => model (WeylBlock.torusModel P)
local notation "A" => ρ.V →L[ℂ] ρ.V

/-! ### Commutation of the torus directions -/

theorem repD_comm (u u' : P.group.E) (hu : u ∈ torusLie P) (hu' : u' ∈ torusLie P) :
    repD ρ u * repD ρ u' = repD ρ u' * repD ρ u := by
  have h := homDifferential_bracket P.group ρ.act ρ.smooth u u'
  rw [torusLie_abelian P u u' hu hu', map_zero] at h
  exact (sub_eq_zero.mp h.symm)

theorem act_comm_repD (t : TK P) (u : P.group.E) (hu : u ∈ torusLie P) :
    ρ.act (t : P.group.G) * repD ρ u = repD ρ u * ρ.act (t : P.group.G) := by
  have h := repD_adG ρ (t : P.group.G) u
  rw [← adMap_eq, adMap_torusLie P t u hu] at h
  calc ρ.act (t : P.group.G) * repD ρ u
      = ρ.act (t : P.group.G) * repD ρ u * (ρ.act (t : P.group.G)⁻¹ * ρ.act (t : P.group.G)) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = ρ.act (t : P.group.G) * repD ρ u * ρ.act (t : P.group.G)⁻¹ * ρ.act (t : P.group.G) := by
        simp only [mul_assoc]
    _ = repD ρ u * ρ.act (t : P.group.G) := by rw [← h]

/-! ### The frame on `G × T_K` -/

instance torusModelNormed : NormedAddCommGroup (WeylBlock.torusModel P) := inferInstance

instance torusModelSpace : NormedSpace ℝ (WeylBlock.torusModel P) := inferInstance

/-- The model of `G × T_K`. -/
abbrev groupTorusModel := (model P.group.E).prod (model (WeylBlock.torusModel P))

local notation "IGT" => groupTorusModel P

instance groupTorusManifold : IsManifold (groupTorusModel P) ∞ (P.group.G × TK P) := inferInstance

instance flagTorusManifold : IsManifold (flagTorusModel P) ∞ (Flag P × TK P) := inferInstance

theorem gfst_smooth : ContMDiff IGT IG ∞ (Prod.fst : P.group.G × TK P → P.group.G) :=
  contMDiff_fst

theorem gsnd_smooth : ContMDiff IGT IT ∞ (Prod.snd : P.group.G × TK P → TK P) :=
  contMDiff_snd

/-- The restriction of the representation to the torus. -/
def torusHom : TK P →* A := ρ.act.comp (isotropyTorus P).subtype

theorem torusHom_smooth : ContMDiff IT 𝓘(ℝ, A) ∞ (torusHom P ρ) :=
  ρ.smooth.comp (WeylBlock.torusData P).contMDiff_subtypeVal

def torusRep : EndMap IT (TK P) ρ.V := ⟨torusHom P ρ, torusHom_smooth P ρ⟩

def torusRepInv : EndMap IT (TK P) ρ.V :=
  ⟨fun k => torusHom P ρ k⁻¹, (torusHom_smooth P ρ).comp (contMDiff_inv _ _)⟩

/-- `dρ(pr_𝔱 θ)` on `G × T_K`. -/
def omT : SmoothForm IGT (P.group.G × TK P) A 1 :=
  SmoothForm.mpullback Prod.fst (gfst_smooth P) (leftForm P ρ (prT P))

/-- `ρ(t)⁻¹ dρ(t)` on `G × T_K`. -/
def bT : SmoothForm IGT (P.group.G × TK P) A 1 :=
  SmoothForm.mpullback Prod.snd (gsnd_smooth P) (logDerivative (torusRep P ρ) (torusRepInv P ρ))

theorem omT_val (x : P.group.G × TK P) (v : Fin 1 → TangentSpace IGT x) :
    ∃ u ∈ torusLie P, ∀ ρ : UnitaryRep P.group, (omT P ρ).1 x v = repD ρ u := by
  refine ⟨prT P (toIdentity P x.1 (mfderiv IGT IG Prod.fst x (v 0))), prT_mem P _, fun ρ => ?_⟩
  change (SmoothForm.mpullback Prod.fst (gfst_smooth P) (leftForm P ρ (prT P))).1 x v = _
  rw [SmoothForm.coe_mpullback]
  exact mpullback_apply Prod.fst (leftForm P ρ (prT P)).1 x v

theorem repD_torusIncl (w : WeylBlock.torusModel P) :
    mfderiv IT 𝓘(ℝ, A) (torusHom P ρ) 1 w = repD ρ (torusIncl P w) :=
  mfderiv_comp_apply_of_eq (I := IT) (I' := IG) (I'' := 𝓘(ℝ, A))
    (g := ρ.act) (f := (isotropyTorus P).subtype) 1
    (ρ.smooth.mdifferentiable (by simp) _)
    ((WeylBlock.torusData P).contMDiff_subtypeVal.mdifferentiable (by simp) _) rfl w

theorem bT_val (x : P.group.G × TK P) (v : Fin 1 → TangentSpace IGT x) :
    ∃ u ∈ torusLie P, ∀ ρ : UnitaryRep P.group, (bT P ρ).1 x v = repD ρ u := by
  refine ⟨torusIncl P (mfderiv IT IT (fun h : TK P => x.2⁻¹ * h) x.2
    (mfderiv IGT IT Prod.snd x (v 0))), ?_, fun ρ => ?_⟩
  · rw [torusLie_eq_range]
    exact ⟨_, rfl⟩
  · change (SmoothForm.mpullback Prod.snd (gsnd_smooth P)
      (logDerivative (torusRep P ρ) (torusRepInv P ρ))).1 x v = _
    rw [SmoothForm.coe_mpullback]
    refine (mpullback_apply Prod.snd (logDerivative (torusRep P ρ) (torusRepInv P ρ)).1 x v).trans ?_
    refine (logDerivative_hom_apply (torusHom P ρ) (torusHom_smooth P ρ) x.2 _).trans ?_
    exact repD_torusIncl P ρ _

/-! ### The base identities on `G × T_K` -/

/-- The gauge transformation `ρ(t)` on `G × T_K`. -/
def torC : EndMap IGT (P.group.G × TK P) ρ.V := EndMap.comp Prod.snd (gsnd_smooth P) (torusRep P ρ)

def torCi : EndMap IGT (P.group.G × TK P) ρ.V :=
  EndMap.comp Prod.snd (gsnd_smooth P) (torusRepInv P ρ)

theorem torCi_mul (x : P.group.G × TK P) : torCi P ρ x * torC P ρ x = 1 := by
  change torusHom P ρ x.2⁻¹ * torusHom P ρ x.2 = 1
  rw [← map_mul, inv_mul_cancel, map_one]

theorem torC_mul (x : P.group.G × TK P) : torC P ρ x * torCi P ρ x = 1 := by
  change torusHom P ρ x.2 * torusHom P ρ x.2⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

theorem bT_eq : bT P ρ = logDerivative (torC P ρ) (torCi P ρ) :=
  mpullback_logDerivative Prod.snd (gsnd_smooth P) _ _

theorem omT_val' (x : P.group.G × TK P) (v : Fin 1 → TangentSpace IGT x) :
    ∃ u ∈ torusLie P, (omT P ρ).1 x v = repD ρ u :=
  (omT_val P x v).elim fun u hu => ⟨u, hu.1, hu.2 ρ⟩

theorem bT_val' (x : P.group.G × TK P) (v : Fin 1 → TangentSpace IGT x) :
    ∃ u ∈ torusLie P, (bT P ρ).1 x v = repD ρ u :=
  (bT_val P x v).elim fun u hu => ⟨u, hu.1, hu.2 ρ⟩

theorem val_comm {a b : A} (ha : ∃ u ∈ torusLie P, a = repD ρ u)
    (hb : ∃ u ∈ torusLie P, b = repD ρ u) : a * b = b * a :=
  ha.elim fun u hu => hb.elim fun u' hu' =>
    comm_of_eq hu.2 hu'.2 (repD_comm P ρ u u' hu.1 hu'.1)

theorem bT_sq : conn (bT P ρ) * conn (bT P ρ) = 0 := by
  have h := hom_anticomm_of_commute odd_one odd_one (bT P ρ) (bT P ρ) fun x v w =>
    val_comm P ρ (bT_val' P ρ x v) (bT_val' P ρ x w)
  exact formAlg_two_torsion_free _ (by
    change conn (bT P ρ) * conn (bT P ρ) + conn (bT P ρ) * conn (bT P ρ) = 0
    nth_rewrite 1 [h]
    exact neg_add_cancel _)

theorem omT_bT : conn (omT P ρ) * conn (bT P ρ) + conn (bT P ρ) * conn (omT P ρ) = 0 := by
  have h := hom_anticomm_of_commute odd_one odd_one (omT P ρ) (bT P ρ) fun x v w =>
    val_comm P ρ (omT_val' P ρ x v) (bT_val' P ρ x w)
  change conn (omT P ρ) * conn (bT P ρ) = -(conn (bT P ρ) * conn (omT P ρ)) at h
  rw [h]
  exact neg_add_cancel _

theorem torC_omT : gaugeElt (torC P ρ) * conn (omT P ρ) = conn (omT P ρ) * gaugeElt (torC P ρ) :=
  hom_comm_of_commute (by simp) (SmoothForm.ofFunction (torC P ρ)) (omT P ρ) fun x v w =>
    (omT_val' P ρ x w).elim fun u hu =>
      comm_of_eq (ofFunction_apply' _ x v) hu.2 (act_comm_repD P ρ x.2 u hu.1)

theorem dAlg_bT : dAlg (conn (bT P ρ)) = 0 := by
  have h := dAlg_conn_logDerivative (torC P ρ) (torCi P ρ) (torCi_mul P ρ) (torC_mul P ρ)
  rw [← bT_eq, bT_sq, neg_zero] at h
  exact h

/-- The gauge transformation `ρ(t)` shifts `d + dρ(pr_𝔱 θ)` by `ρ(t)⁻¹dρ(t)`. -/
theorem gauge_torC :
    GradedDifferential.gauge dAlg (gaugeElt (torC P ρ)) (gaugeElt (torCi P ρ)) (conn (omT P ρ)) =
      conn (omT P ρ) + conn (bT P ρ) := by
  have hci : gaugeElt (torCi P ρ) * gaugeElt (torC P ρ) = 1 :=
    gaugeElt_mul _ _ (torCi_mul P ρ)
  rw [GradedDifferential.gauge, gaugeElt_mul_dAlg, ← bT_eq, mul_assoc, ← torC_omT, ← mul_assoc,
    hci, one_mul]

theorem bT_parallel :
    dAlg (conn (bT P ρ)) + conn (omT P ρ) * conn (bT P ρ) + conn (bT P ρ) * conn (omT P ρ) = 0 ∧
      conn (bT P ρ) * GradedDifferential.curv dAlg (conn (omT P ρ)) =
        GradedDifferential.curv dAlg (conn (omT P ρ)) * conn (bT P ρ) :=
  parallel_of_anticomm isGradedDerivation (eps_conn _) (eps_conn _) (dAlg_bT P ρ) (omT_bT P ρ)

/-! ### Pulling back from `G/T_K × T_K` -/

/-- The projection `G × T_K → G/T_K × T_K`. -/
def flagProj (x : P.group.G × TK P) : Flag P × TK P := (QuotientGroup.mk x.1, x.2)

theorem flagProj_submersion : IsSubmersion IGT (flagTorusModel P) ∞ (flagProj P) :=
  (quotient_submersion P).prodMap Manifold.IsSubmersion.id

theorem flagProj_smooth : ContMDiff IGT (flagTorusModel P) ∞ (flagProj P) :=
  (flagProj_submersion P).contMDiff

theorem flagProj_surjective : Function.Surjective (flagProj P) :=
  QuotientGroup.mk_surjective.prodMap Function.surjective_id

theorem pullFlag_injective :
    Function.Injective (pullAlg (V := ρ.V) (flagProj P) (flagProj_smooth P)) :=
  pullAlg_injective _ _ (flagProj_surjective P)
    ((flagProj_submersion P).surjective_mfderiv (by simp))

/-- The frame `ρ(g)` on `G × T_K`. -/
def frameR : EndMap IGT (P.group.G × TK P) ρ.V :=
  EndMap.comp Prod.fst (gfst_smooth P) (repGauge P ρ)

def frameRi : EndMap IGT (P.group.G × TK P) ρ.V :=
  EndMap.comp Prod.fst (gfst_smooth P) (repGaugeInv P ρ)

theorem frameRi_mul : gaugeElt (frameRi P ρ) * gaugeElt (frameR P ρ) = 1 :=
  gaugeElt_mul _ _ fun x => by
    change ρ.act x.1⁻¹ * ρ.act x.1 = 1
    rw [← map_mul, inv_mul_cancel, map_one]

theorem frameR_mul : gaugeElt (frameR P ρ) * gaugeElt (frameRi P ρ) = 1 :=
  gaugeElt_mul _ _ fun x => by
    change ρ.act x.1 * ρ.act x.1⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]

/-- The canonical connection pulled back to `G/T_K × T_K`. -/
def connN : SmoothForm (flagTorusModel P) (Flag P × TK P) A 1 :=
  SmoothForm.mpullback Prod.fst (fst_smooth P) (canonicalFormFlag P ρ)

/-- The gauge transformation `ρ ∘ κ`. -/
def gaugeN : EndMap (flagTorusModel P) (Flag P × TK P) ρ.V :=
  repMap ρ (conjFamily P) (conjFamily_smooth P)

def gaugeNi : EndMap (flagTorusModel P) (Flag P × TK P) ρ.V :=
  repMap ρ (fun n => (conjFamily P n)⁻¹) (conjFamily_smooth P).inv

theorem gaugeNi_mul (x : Flag P × TK P) : gaugeNi P ρ x * gaugeN P ρ x = 1 := by
  change ρ.act (conjFamily P x)⁻¹ * ρ.act (conjFamily P x) = 1
  rw [← map_mul, inv_mul_cancel, map_one]

theorem gaugeN_mul (x : Flag P × TK P) : gaugeN P ρ x * gaugeNi P ρ x = 1 := by
  change ρ.act (conjFamily P x) * ρ.act (conjFamily P x)⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

/-- The difference of the gauge transformed and the canonical connection. -/
def shiftN : SmoothForm (flagTorusModel P) (Flag P × TK P) A 1 :=
  gaugeForm (gaugeN P ρ) (gaugeNi P ρ) (connN P ρ) - connN P ρ

set_option maxHeartbeats 2000000 in
theorem pull_connN :
    pullAlg (flagProj P) (flagProj_smooth P) (conn (connN P ρ)) =
      GradedDifferential.gauge dAlg (gaugeElt (frameRi P ρ)) (gaugeElt (frameR P ρ))
        (conn (omT P ρ)) := by
  have e : SmoothForm.mpullback (flagProj P) (flagProj_smooth P) (connN P ρ) =
      SmoothForm.mpullback Prod.fst (gfst_smooth P) (canonicalFormG P ρ) :=
    (mpullback_mpullback Prod.fst (fst_smooth P) (flagProj P) (flagProj_smooth P)
      (canonicalFormFlag P ρ)).trans ((mpullback_congr_fun rfl _ _ _).trans
        ((mpullback_mpullback QuotientGroup.mk (mk_smooth P) Prod.fst (gfst_smooth P)
          (canonicalFormFlag P ρ)).symm.trans (congrArg _ (mpullback_canonicalFormFlag P ρ))))
  have e2 : pullAlg (flagProj P) (flagProj_smooth P) (conn (connN P ρ)) =
      pullAlg Prod.fst (gfst_smooth P) (conn (canonicalFormG P ρ)) :=
    (pullAlg_conn _ _ _).trans ((congrArg conn e).trans (pullAlg_conn _ _ _).symm)
  rw [e2, conn_canonicalFormG, pullAlg_gauge, pullAlg_gaugeElt, pullAlg_gaugeElt, pullAlg_conn]
  rfl

theorem pull_gaugeN :
    pullAlg (flagProj P) (flagProj_smooth P) (gaugeElt (gaugeN P ρ)) =
      gaugeElt (frameR P ρ) * gaugeElt (torC P ρ) * gaugeElt (frameRi P ρ) := by
  rw [pullAlg_gaugeElt, gaugeElt_mul_gaugeElt, gaugeElt_mul_gaugeElt]
  refine gaugeElt_congr fun x => ?_
  change ρ.act (conjFamily P (QuotientGroup.mk x.1, x.2)) =
    ρ.act x.1 * ρ.act (x.2 : P.group.G) * ρ.act x.1⁻¹
  rw [conjFamily_mk, map_mul, map_mul]

theorem pull_gaugeNi :
    pullAlg (flagProj P) (flagProj_smooth P) (gaugeElt (gaugeNi P ρ)) =
      gaugeElt (frameR P ρ) * gaugeElt (torCi P ρ) * gaugeElt (frameRi P ρ) := by
  rw [pullAlg_gaugeElt, gaugeElt_mul_gaugeElt, gaugeElt_mul_gaugeElt]
  refine gaugeElt_congr fun x => ?_
  change ρ.act (conjFamily P (QuotientGroup.mk x.1, x.2))⁻¹ =
    ρ.act x.1 * ρ.act ((x.2⁻¹ : TK P) : P.group.G) * ρ.act x.1⁻¹
  rw [conjFamily_mk, ← map_mul, ← map_mul]
  congr 1
  simp [mul_assoc]

set_option maxHeartbeats 2000000 in
/-- In the frame `ρ(g)`, the shift is `ρ(t)⁻¹dρ(t)`. -/
theorem pull_shiftN :
    pullAlg (flagProj P) (flagProj_smooth P) (conn (shiftN P ρ)) =
      gaugeElt (frameR P ρ) * conn (bT P ρ) * gaugeElt (frameRi P ρ) := by
  have hd := isGradedDerivation (I := IGT) (M := P.group.G × TK P) (V := ρ.V)
  have hci : gaugeElt (torCi P ρ) * gaugeElt (torC P ρ) = 1 :=
    gaugeElt_mul _ _ (torCi_mul P ρ)
  have hf := GradedDifferential.gauge_frame hd (eps_gaugeElt (frameR P ρ))
    (eps_gaugeElt (frameRi P ρ)) (frameRi_mul P ρ) (frameR_mul P ρ) (conn (omT P ρ))
    (eps_gaugeElt (torC P ρ)) hci
  rw [gauge_torC, add_sub_cancel_left] at hf
  have h1 : conn (shiftN P ρ) =
      GradedDifferential.gauge dAlg (gaugeElt (gaugeN P ρ)) (gaugeElt (gaugeNi P ρ))
        (conn (connN P ρ)) - conn (connN P ρ) :=
    (hom_sub 1 _ _).trans (congrArg (· - conn (connN P ρ)) (conn_gaugeForm _ _ _))
  refine ((congrArg (pullAlg (flagProj P) (flagProj_smooth P)) h1).trans ?_).trans hf
  rw [map_sub, pullAlg_gauge, pull_gaugeN, pull_gaugeNi, pull_connN]

set_option maxHeartbeats 2000000 in
theorem pull_curvN :
    pullAlg (flagProj P) (flagProj_smooth P) (curvAlg (connN P ρ)) =
      gaugeElt (frameR P ρ) * GradedDifferential.curv dAlg (conn (omT P ρ)) *
        gaugeElt (frameRi P ρ) := by
  have hd := isGradedDerivation (I := IGT) (M := P.group.G × TK P) (V := ρ.V)
  refine (pullAlg_curv _ _ _).trans ?_
  rw [pull_connN]
  exact GradedDifferential.curv_gauge hd (eps_conn _) (eps_gaugeElt (frameRi P ρ))
    (eps_gaugeElt (frameR P ρ)) (frameR_mul P ρ) (frameRi_mul P ρ)

/-! ### The perturbation hypotheses on `G/T_K × T_K` -/

set_option maxHeartbeats 2000000 in
theorem shiftN_sq : conn (shiftN P ρ) * conn (shiftN P ρ) = 0 := by
  apply pullFlag_injective P ρ
  rw [map_mul, pull_shiftN, map_zero, conj_mul (frameRi_mul P ρ), bT_sq, mul_zero, zero_mul]

set_option maxHeartbeats 2000000 in
theorem shiftN_parallel :
    dAlg (conn (shiftN P ρ)) + conn (connN P ρ) * conn (shiftN P ρ) +
      conn (shiftN P ρ) * conn (connN P ρ) = 0 := by
  have hd := isGradedDerivation (I := IGT) (M := P.group.G × TK P) (V := ρ.V)
  apply pullFlag_injective P ρ
  rw [map_zero, map_add, map_add, map_mul, map_mul, pullAlg_dAlg, pull_shiftN, pull_connN,
    GradedDifferential.covariant_frame hd (eps_gaugeElt (frameR P ρ))
      (eps_gaugeElt (frameRi P ρ)) (frameRi_mul P ρ) (frameR_mul P ρ) (conn (omT P ρ))
      (eps_conn (bT P ρ)), (bT_parallel P ρ).1, mul_zero, zero_mul]

set_option maxHeartbeats 2000000 in
theorem shiftN_comm :
    conn (shiftN P ρ) * curvAlg (connN P ρ) = curvAlg (connN P ρ) * conn (shiftN P ρ) := by
  apply pullFlag_injective P ρ
  rw [map_mul, map_mul, pull_shiftN, pull_curvN, conj_mul (frameRi_mul P ρ),
    conj_mul (frameRi_mul P ρ), (bT_parallel P ρ).2]

/-! ### The weight form -/

/-- The form `tr(ρ(t)⁻¹dρ(t) · F^k)` on `G × T_K`, where `F` is the curvature of
`d + dρ(pr_𝔱 θ)`. -/
def weightForm (k : ℕ) : SmoothForm IGT (P.group.G × TK P) ℂ (2 * k + 1) :=
  (trAlg (conn (bT P ρ) * GradedDifferential.curv dAlg (conn (omT P ρ)) ^ k)) (2 * k + 1)

/-- The corresponding form on `G/T_K × T_K`. -/
def shiftTrace (k : ℕ) : SmoothForm (flagTorusModel P) (Flag P × TK P) ℂ (2 * k + 1) :=
  (trAlg (conn (shiftN P ρ) * curvAlg (connN P ρ) ^ k)) (2 * k + 1)

set_option maxHeartbeats 2000000 in
theorem mpullback_shiftTrace (k : ℕ) :
    SmoothForm.mpullback (flagProj P) (flagProj_smooth P) (shiftTrace P ρ k) =
      weightForm P ρ k := by
  rw [shiftTrace, ← pullScalar_apply, ← trAlg_pullAlg, map_mul, map_pow, pull_shiftN, pull_curvN,
    conj_pow' (frameRi_mul P ρ) (frameR_mul P ρ), conj_mul (frameRi_mul P ρ), mul_assoc,
    tr_comm _ _ (eps_gaugeElt (frameR P ρ)), mul_assoc, frameRi_mul, mul_one]
  rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The odd Chern form of `ρ ∘ κ` is, up to an exact form, a multiple of the trace form of the
canonical connection. -/
theorem oddChernForm_gaugeN_exact (k : ℕ) :
    ∃ β : SmoothForm (flagTorusModel P) (Flag P × TK P) ℝ (2 * k),
      oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k +
        SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1)))
          (((k + 1 : ℕ) : ℝ) • shiftTrace P ρ k) = mextDerivₗ (flagTorusModel P) (2 * k) β := by
  have hp := transgression_perturb (connN P ρ) (shiftN P ρ) (shiftN_sq P ρ) (shiftN_parallel P ρ)
    (shiftN_comm P ρ) k
  have e : connN P ρ + shiftN P ρ = gaugeForm (gaugeN P ρ) (gaugeNi P ρ) (connN P ρ) :=
    add_sub_cancel _ _
  refine (oddChernForm_add_transgression_exact (gaugeN P ρ) (gaugeNi P ρ)
    (gaugeNi_mul P ρ) (gaugeN_mul P ρ) (connN P ρ) k).imp fun β hβ => ?_
  have hp' : transgression (pathForm (connN P ρ)
      (gaugeForm (gaugeN P ρ) (gaugeNi P ρ) (connN P ρ))) (k + 1) (2 * k + 1) =
      ((k + 1 : ℕ) : ℝ) • shiftTrace P ρ k :=
    (congrArg (fun z => transgression (pathForm (connN P ρ) z) (k + 1) (2 * k + 1)) e.symm).trans
      hp
  exact (congrArg (fun z => oddChernForm (gaugeN P ρ) (gaugeNi P ρ) k +
    SmoothForm.mapCoeff (reMul (evenCoefficient (k + 1))) z) hp'.symm).trans hβ

end CartanDetection
