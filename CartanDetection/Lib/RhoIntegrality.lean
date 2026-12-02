module
public import CartanDetection.Lib.CoverPeriods
public import CartanDetection.Lib.InvolutionData
public import CartanDetection.Lib.WeylNumerators
public import CartanDetection.Lib.ConstructionLemmasB
public import CartanDetection.Lib.FundamentalList
public import CartanDetection.Lib.CharacterExp
public import CartanDetection.Lib.TwistedWeylLinear

/-! Integrality of `ρ_K - ½ ∑ θ_i` on the periods of the isotropy torus.

For a period `u` of `exp_G` in `Lie(T_K)` and a spin frame of `𝔭` with rotation speeds `θ_i`,
`ρ_K(u) - ½ ∑ θ_i(u) ∈ 2πℤ`. The proof compares the total rotation speed of `ad u` on `𝔤` in two
orthonormal rotation frames, one made of the root planes of `G` for the ambient torus and one made
of the root planes of `𝔨` and a spin frame of `𝔭`, and uses that the half-sum of the positive roots
of `G` is the sum of the fundamental weights, hence integral on periods since `G` is simply
connected. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
namespace RhoIntegrality

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} (P : Presentation X)

set_option quotPrecheck false in
local notation "Φ" => (positiveRootsK_finite P).toFinset

/-! ### Rotation speeds on periods -/

/-- If `ad u` rotates an orthonormal pair with speed `a` and `exp u = 1`, then `cos a = 1`. -/
theorem cos_eq_one_of_pair (u x y : P.group.E) (a : ℝ)
    (hx : groupBracket P.group u x = a • y) (hy : groupBracket P.group u y = -a • x)
    (hxx : P.B x x = 1) (hyx : P.B y x = 0)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) u = 1) :
    Real.cos a = 1 := by
  have h := adG_exp_pair P.group u x y a hx hy 1
  rw [one_smul, h1, adG_one, mul_one] at h
  have h2 := congrArg (fun v : P.group.E => P.B v x) h
  have h3 := B_comb P x y x (Real.cos a) (Real.sin a)
  have h6 : (1 : ℝ) = Real.cos a * 1 + Real.sin a * 0 :=
    hxx.symm.trans ((h2.trans h3).trans
      (congrArg₂ (fun p q : ℝ => Real.cos a * p + Real.sin a * q) hxx hyx))
  linarith

theorem exists_int_of_pair (u x y : P.group.E) (a : ℝ)
    (hx : groupBracket P.group u x = a • y) (hy : groupBracket P.group u y = -a • x)
    (hxx : P.B x x = 1) (hyx : P.B y x = 0)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) u = 1) :
    ∃ n : ℤ, a = 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff a).mp (cos_eq_one_of_pair P u x y a hx hy hxx hyx h1)
  exact ⟨n, by rw [← hn]; ring⟩

/-! ### The ambient torus as toral data -/

/-- The Lie algebra of the ambient torus inside the inner product space `𝔤`. -/
def tA : Submodule ℝ (BSpace P) := subgroupLie P.group (ambientTorus P)

theorem toralDataA : ToralCasimir.ToralData (bBracket P) ⊤ (tA P) where
  skew x y := groupBracket_skew P x y
  jacobi x y z := (toralData P).jacobi x y z
  inv x y z := (toralData P).inv x y z
  tk := le_top
  closed _ _ _ _ := trivial
  abelian x hx y hy := ambientLie_abelian P x y hx hy
  central x _ hc := (mem_subgroupLie_ambientTorus P x).mpr fun u hu =>
    hc u (torusLie_le_ambient P hu)

theorem roots_eq : ToralCasimir.roots (bBracket P) ⊤ (tA P) =
    adjointRoots P.group (ambientTorus P) ⊤ := rfl

open Classical in
/-- The positive roots of `G` for the ambient torus at the chamber point, as linear forms on the
Lie algebra `tA P` of the ambient torus. -/
def PhiG : Finset (Module.Dual ℝ (tA P)) :=
  (adjointRoots_finite P.group (ambientTorus P) ⊤).toFinset.filter
    (fun β => 0 < β (ambientChamberPoint P))

/-- The chamber point in `tA P`. -/
def chamberA : tA P := ambientChamberPoint P

theorem mem_PhiG (β : Module.Dual ℝ (tA P)) :
    β ∈ PhiG P ↔ β ∈ ToralCasimir.roots (bBracket P) ⊤ (tA P) ∧ 0 < β (chamberA P) := by
  classical
  exact Finset.mem_filter.trans (and_congr (Set.Finite.mem_toFinset _) Iff.rfl)

/-! ### An orthonormal rotation frame of `𝔤` from `𝔨` and `𝔭` -/

variable {P}

/-- The root vectors of a root frame, indexed by a sign. -/
def kvec (R : RootFrame P) (α : Φ) (c : Bool) : P.group.E := bif c then R.y α else R.x α

theorem kvec_mem (R : RootFrame P) (α : Φ) (c : Bool) : kvec R α c ∈ sigmaEigenspace P 1 := by
  cases c
  · exact R.x_mem α
  · exact R.y_mem α

open Classical in
theorem kvec_inner (R : RootFrame P) (α β : Φ) (c c' : Bool) :
    P.B (kvec R α c) (kvec R β c') = if α = β ∧ c = c' then 1 else 0 := by
  have hyx (α β : Φ) : P.B (R.y α) (R.x β) = 0 := (P.symmB _ _).trans (R.xy β α)
  by_cases hab : α = β
  · subst hab
    cases c <;> cases c' <;> simp [kvec, R.xx_self, R.yy_self, R.xy, hyx]
  · cases c <;> cases c' <;> simp [kvec, hab, R.xx_ne _ _ hab, R.yy_ne _ _ hab, R.xy, hyx]

theorem kvec_torus (R : RootFrame P) (α : Φ) (c : Bool) (w : P.group.E) (hw : w ∈ torusLie P) :
    P.B (kvec R α c) w = 0 := by
  refine (P.symmB _ _).trans ?_
  cases c
  · exact R.tx w hw α
  · exact R.ty w hw α

theorem bracket_kvec (R : RootFrame P) (α : Φ) (u : torusLie P) :
    groupBracket P.group u (kvec R α false) = (α : Weight P) u • kvec R α true ∧
      groupBracket P.group u (kvec R α true) = -((α : Weight P) u) • kvec R α false :=
  R.rot α u

/-- The vectors of the frame of `𝔤` assembled from a root frame of `𝔨`, an orthonormal basis of
`Lie(T_K)` and a spin frame of `𝔭`. -/
def kpVec {r k : ℕ} (R : RootFrame P)
    (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1)))
    (bt : OrthonormalBasis (Fin (finrank ℝ (tB P))) ℝ (tB P)) :
    ((Φ ⊕ Fin r) × Bool) ⊕ (Fin (finrank ℝ (tB P)) ⊕ Fin k) → BSpace P
  | .inl (.inl α, c) => kvec R α c
  | .inl (.inr i, c) => (b (.inl (i, c)) : P.group.E)
  | .inr (.inl j) => (bt j : BSpace P)
  | .inr (.inr j) => (b (.inr j) : P.group.E)

theorem kpVec_orthonormal {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (R : RootFrame P)
    (bt : OrthonormalBasis (Fin (finrank ℝ (tB P))) ℝ (tB P)) :
    Orthonormal ℝ (kpVec R b bt) := by
  classical
  have hbt (i j) : P.B ((bt i : BSpace P) : P.group.E) ((bt j : BSpace P) : P.group.E) =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp bt.orthonormal i j
  have hKP (α : Φ) (c : Bool) (w : P.group.E) (hw : w ∈ sigmaEigenspace P (-1)) :
      P.B (kvec R α c) w = 0 := metric_fixed_tangent P _ _ (kvec_mem R α c) hw
  have hPK (α : Φ) (c : Bool) (w : P.group.E) (hw : w ∈ sigmaEigenspace P (-1)) :
      P.B w (kvec R α c) = 0 := (P.symmB _ _).trans (hKP α c w hw)
  have hTK (α : Φ) (c : Bool) (w : P.group.E) (hw : w ∈ torusLie P) :
      P.B w (kvec R α c) = 0 := (P.symmB _ _).trans (kvec_torus R α c w hw)
  have hTP (w v : P.group.E) (hw : w ∈ torusLie P) (hv : v ∈ sigmaEigenspace P (-1)) :
      P.B w v = 0 := metric_fixed_tangent P _ _ (torusLie_le P hw) hv
  have hPT (w v : P.group.E) (hw : w ∈ torusLie P) (hv : v ∈ sigmaEigenspace P (-1)) :
      P.B v w = 0 := (P.symmB _ _).trans (hTP w v hw hv)
  rw [orthonormal_iff_ite]
  rintro (⟨α | i, c⟩ | j | j) (⟨β | i', c'⟩ | j' | j')
  · refine (kvec_inner R α β c c').trans ?_
    simp [Prod.ext_iff]
  · refine (hKP α c _ (b _).prop).trans ?_; simp
  · refine (kvec_torus R α c _ (bt j').prop).trans ?_; simp
  · refine (hKP α c _ (b _).prop).trans ?_; simp
  · refine (hPK β c' _ (b _).prop).trans ?_; simp
  · refine (hθ.1 _ _).trans ?_
    simp [Prod.ext_iff]
  · refine (hPT _ _ (bt j').prop (b _).prop).trans ?_; simp
  · refine (hθ.1 _ _).trans ?_; simp
  · refine (hTK β c' _ (bt j).prop).trans ?_; simp
  · refine (hTP _ _ (bt j).prop (b _).prop).trans ?_; simp
  · refine (hbt j j').trans ?_; simp
  · refine (hTP _ _ (bt j).prop (b _).prop).trans ?_; simp
  · refine (hPK β c' _ (b _).prop).trans ?_; simp
  · refine (hθ.1 _ _).trans ?_; simp
  · refine (hPT _ _ (bt j').prop (b _).prop).trans ?_; simp
  · refine (hθ.1 _ _).trans ?_; simp

theorem kpVec_span {r k : ℕ}
    (b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))) (R : RootFrame P)
    (bt : OrthonormalBasis (Fin (finrank ℝ (tB P))) ℝ (tB P)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (kpVec R b bt)) := by
  intro z _
  set S := Submodule.span ℝ (Set.range (kpVec R b bt))
  have hmem (i) : kpVec R b bt i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hK (w : P.group.E) (hw : w ∈ sigmaEigenspace P 1) : (w : BSpace P) ∈ S := by
    rw [R.expand w hw]
    refine S.add_mem ?_ (S.sum_mem fun α _ => S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
    · have h := bt.sum_repr' ⟨prT P w, prT_mem P w⟩
      have h2 : (prT P w : BSpace P) = ∑ j, ⟪bt j, (⟨prT P w, prT_mem P w⟩ : tB P)⟫_ℝ •
          (bt j : BSpace P) := by
        have := congrArg Subtype.val h
        rw [Submodule.coe_sum] at this
        exact this.symm
      rw [h2]
      exact S.sum_mem fun j _ => S.smul_mem _ (hmem (.inr (.inl j)))
    · exact hmem (.inl (.inl α, false))
    · exact hmem (.inl (.inl α, true))
  have hP (w : P.group.E) (hw : w ∈ sigmaEigenspace P (-1)) : (w : BSpace P) ∈ S := by
    have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at h
    have hb (i) : ((b i : P.group.E) : BSpace P) ∈ S := by
      rcases i with ⟨i, c⟩ | j
      · exact hmem (.inl (.inr i, c))
      · exact hmem (.inr (.inr j))
    have e : (w : BSpace P) = ∑ i, b.repr ⟨w, hw⟩ i • ((b i : P.group.E) : BSpace P) := h.symm
    have hs := S.sum_mem (fun i (_ : i ∈ Finset.univ) => S.smul_mem (b.repr ⟨w, hw⟩ i) (hb i))
    exact (congrArg (fun v : BSpace P => v ∈ S) e).mpr hs
  have hz := prK_add_tangentProjection P z
  change z ∈ S
  rw [← hz]
  exact S.add_mem (hK _ (prK_mem P z)) (hP _ (tangentProjection_mem P z))

/-- The orthonormal basis of `𝔤` assembled from `𝔨` and `𝔭`. -/
def kpBasis {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (R : RootFrame P)
    (bt : OrthonormalBasis (Fin (finrank ℝ (tB P))) ℝ (tB P)) :
    OrthonormalBasis (((Φ ⊕ Fin r) × Bool) ⊕ (Fin (finrank ℝ (tB P)) ⊕ Fin k)) ℝ
      (⊤ : Submodule ℝ (BSpace P)) :=
  (OrthonormalBasis.mk (kpVec_orthonormal hθ R bt) (kpVec_span b R bt)).map
    (LinearIsometryEquiv.ofTop (E := BSpace P) (p := ⊤) (hp := rfl)).symm

theorem kpBasis_apply {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (R : RootFrame P)
    (bt : OrthonormalBasis (Fin (finrank ℝ (tB P))) ℝ (tB P)) (i) :
    (kpBasis hθ R bt i : BSpace P) = kpVec R b bt i := by
  simp [kpBasis]

/-! ### Total rotation speed of `ad u` -/

/-- An element of `Lie(T_K)` viewed in the Lie algebra of the ambient torus. -/
abbrev toAmbient (u : torusLie P) : subgroupLie P.group (ambientTorus P) :=
  Submodule.inclusion (torusLie_le_ambient P) u

/-- The total rotation speed of `ad u` on `𝔤` computed with the roots of `G` agrees with the one
computed with the roots of `K` and the speeds of a spin frame. -/
theorem sum_abs_roots_eq {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (u : torusLie P) :
    ∑ β ∈ PhiG P, |β (toAmbient u)| = ∑ α ∈ Φ, |(α : Weight P) u| + ∑ i, |θ i u| := by
  classical
  obtain ⟨R⟩ := exists_rootFrame P
  let bt := stdOrthonormalBasis ℝ (tB P)
  let e := kpBasis hθ R bt
  have he := kpBasis_apply hθ R bt
  obtain ⟨btA, x, y, bG, hxy, hbt, hb⟩ := ToralCasimir.exists_adapted_basis (toralDataA P)
    (chamberA P) (fun α hα => chamberPoint_regular_ambient P α hα) (PhiG P)
    (fun α => mem_PhiG P α)
  let A : BSpace P →ₗ[ℝ] BSpace P := bBracket P (u : P.group.E)
  let a : Φ ⊕ Fin r → ℝ := Sum.elim (fun α => (α : Weight P) u) (fun i => θ i u)
  have hA1 (i : Φ ⊕ Fin r) : A (kpVec R b bt (.inl (i, false))) =
      a i • kpVec R b bt (.inl (i, true)) := by
    rcases i with α | i
    · exact (bracket_kvec R α u).1
    · exact (hθ.2.1 i u).1
  have hA2 (i : Φ ⊕ Fin r) : A (kpVec R b bt (.inl (i, true))) =
      -(a i) • kpVec R b bt (.inl (i, false)) := by
    rcases i with α | i
    · exact (bracket_kvec R α u).2
    · exact (hθ.2.1 i u).2
  have hA3 (j : Fin (finrank ℝ (tB P)) ⊕ Fin k) : A (kpVec R b bt (.inr j)) = 0 := by
    rcases j with j | j
    · exact torusLie_abelian P _ _ u.prop (bt j).prop
    · exact hθ.2.2 u j
  -- the root planes of `G`
  have hGx (β : PhiG P) : (bG (.inr (β, false)) : BSpace P) = x β := (hb β).1
  have hGy (β : PhiG P) : (bG (.inr (β, true)) : BSpace P) = y β := (hb β).2
  have hGon : Orthonormal ℝ (fun q : PhiG P × Bool => bif q.2 then y q.1 else x q.1) := by
    have h := (bG.orthonormal.comp _ (Sum.inr_injective (α := Fin (finrank ℝ (tA P))))).comp_linearIsometry
      (Submodule.subtypeₗᵢ ⊤)
    convert h using 1
    funext ⟨β, c⟩
    cases c
    · exact (hGx β).symm
    · exact (hGy β).symm
  have hle1 : ∑ β : PhiG P, |β.val (toAmbient u)| ≤ ∑ i, |a i| := by
    refine sum_abs_speed_le e A a ?_ ?_ ?_ x y (fun _ => trivial) hGon
      (fun β => β.val (toAmbient u)) (fun β => ((hxy β).2.2.1 (toAmbient u)).1)
    · intro i; rw [he, he]; exact hA1 i
    · intro i; rw [he, he]; exact hA2 i
    · intro j; rw [he]; exact hA3 j
  -- the frame of `G` as normal form
  let e' := bG.reindex (Equiv.sumComm _ _)
  have he' (q : PhiG P × Bool) : (e' (.inl q) : BSpace P) = bG (.inr q) := by
    simp [e', OrthonormalBasis.reindex_apply]
  have he'' (j : Fin (finrank ℝ (tA P))) : (e' (.inr j) : BSpace P) = bG (.inl j) := by
    simp [e', OrthonormalBasis.reindex_apply]
  have hKon : Orthonormal ℝ (fun q : (Φ ⊕ Fin r) × Bool =>
      bif q.2 then kpVec R b bt (.inl (q.1, true)) else kpVec R b bt (.inl (q.1, false))) := by
    have h := (kpVec_orthonormal hθ R bt).comp _
      (Sum.inl_injective (β := Fin (finrank ℝ (tB P)) ⊕ Fin k))
    convert h using 1
    funext ⟨i, c⟩
    cases c <;> rfl
  have hle2 : ∑ i, |a i| ≤ ∑ β : PhiG P, |β.val (toAmbient u)| := by
    refine sum_abs_speed_le e' A (fun β => β.val (toAmbient u)) ?_ ?_ ?_
      (fun i => kpVec R b bt (.inl (i, false))) (fun i => kpVec R b bt (.inl (i, true)))
      (fun _ => trivial) hKon a hA1
    · intro β; rw [he', he', hGx, hGy]; exact ((hxy β).2.2.1 (toAmbient u)).1
    · intro β; rw [he', he', hGx, hGy]; exact ((hxy β).2.2.1 (toAmbient u)).2
    · intro j
      rw [he'', hbt]
      exact ambientLie_abelian P _ _ (torusLie_le_ambient P u.prop) (btA j).prop
  have hsum : ∑ i, |a i| = ∑ α ∈ Φ, |(α : Weight P) u| + ∑ i, |θ i u| := by
    rw [Fintype.sum_sum_type]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort Φ (fun α => |α u|)]
  rw [← hsum, ← le_antisymm hle1 hle2]
  exact (Finset.sum_coe_sort (PhiG P) (fun β => |β (toAmbient u)|)).symm

/-! ### Rotation speeds on periods are multiples of `2π` -/

theorem PhiG_period {β : Module.Dual ℝ (tA P)} (hβ : β ∈ PhiG P) (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ n : ℤ, β (toAmbient u) = 2 * Real.pi * n := by
  obtain ⟨hr, -⟩ := (mem_PhiG P β).mp hβ
  obtain ⟨x, y, -, -, hp, hxx⟩ := ToralCasimir.exists_unit_pair (toralDataA P) hr
  have hxy := hp.orth (toralDataA P) hr.1
  exact exists_int_of_pair P u x y _ (hp (toAmbient u)).1 (hp (toAmbient u)).2 hxx
    ((P.symmB _ _).trans hxy) h1

theorem rootK_period (α : Φ) (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ n : ℤ, (α : Weight P) u = 2 * Real.pi * n := by
  obtain ⟨R⟩ := exists_rootFrame P
  exact exists_int_of_pair P u (R.x α) (R.y α) _ (R.rot α u).1 (R.rot α u).2 (R.xx_self α)
    ((P.symmB _ _).trans (R.xy α α)) h1

theorem spin_period {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) (i : Fin r) :
    ∃ n : ℤ, θ i u = 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hθ.cos_period u h1 i)
  exact ⟨n, by rw [← hn]; ring⟩

/-- Weights of representations of `G` on the ambient torus are integral on periods. -/
theorem weight_period {ρ : UnitaryRep P.group} (v : ρ.V) (hv : v ≠ 0)
    (μ : TorusWeight P.group (ambientTorus P)) (u : torusLie P)
    (hμ : repD ρ (toAmbient u).val v = (Complex.I * (μ (toAmbient u) : ℂ)) • v)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ n : ℤ, μ (toAmbient u) = 2 * Real.pi * n := by
  have he := act_exp_eigen ρ _ v _ hμ
  have h1' : mulInvariantExp (I := model P.group.E) (G := P.group.G)
      ((toAmbient u : subgroupLie P.group (ambientTorus P)) : P.group.E) = 1 := h1
  rw [h1', map_one] at he
  have h4 : Complex.exp (Complex.I * (μ (toAmbient u) : ℂ)) • v = (1 : ℂ) • v := by
    rw [one_smul]; exact he.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (smul_left_injective ℂ hv h4)
  refine ⟨n, ?_⟩
  have h6 := congrArg Complex.im hn
  simp at h6
  linarith

/-! ### The half-sum of the positive roots of `G` -/

section Weyl
open FundamentalList ToralCartan InvolutionData LieAlgebra

/-- The positive roots of `G` sum to `2` on every simple coroot. -/
theorem sum_PhiG_coroot (d : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P))
    (j : Fin d.rank) : ∑ β ∈ PhiG P, β (d.coroot j) = 2 := by
  classical
  have : SimplyConnectedSpace P.group.G := P.simplyConnected
  have : Fact (IsMaximalTorus (ambientTorus P)) := ⟨ambientTorus_isMaximalTorus P⟩
  have hreg := chamberPoint_regular_ambient P
  let PC := IsKilling.rootSystem (complexSub (realTorus P.group (ambientTorus P)))
  let bs := adaptedBase P.group (ambientTorus P) (ambientChamberPoint P) hreg
  obtain ⟨i, hi⟩ := exists_realRoot_eq P.group (ambientTorus P) (d.root j)
    (simpleReal_subset P.group (ambientTorus P) _ (d.root_mem j))
  have his : i ∈ bs.support := (mem_adaptedBase_support _ _ _ hreg i).mpr
    ((realRoot_mem_simple_iff _ _ _ i).mp (hi ▸ d.root_mem j))
  obtain ⟨h, hth, hcor⟩ := exists_realCoroot P.group (ambientTorus P) i
  have hdh : d.coroot j = h := isCoroot_unique P (d.isCoroot j) (hi ▸ hcor)
  have hpair (k) : ((realRoot P.group (ambientTorus P) k h : ℝ) : ℂ) = PC.pairing k i := by
    have h3 := realRoot_spec P.group (ambientTorus P) k h
    rw [hth, map_smul, smul_eq_mul] at h3
    have h4 := mul_left_cancel₀ Complex.I_ne_zero h3
    exact h4.symm
  have h2 := TauCeti.coroot'_twoWeylVector PC bs his
  rw [TauCeti.twoWeylVector_def, map_sum] at h2
  simp only [RootPairing.root_coroot'_eq_pairing] at h2
  have hbij : ∑ k ∈ TauCeti.posRootsFinset PC bs, realRoot P.group (ambientTorus P) k h =
      ∑ β ∈ PhiG P, β h := by
    refine Finset.sum_bij (fun k _ => (realRoot P.group (ambientTorus P) k : Module.Dual ℝ (tA P)))
      (fun k hk => ?_) (fun k _ k' _ hkk => realRoot_injective _ _ hkk) (fun β hβ => ?_)
      (fun k _ => rfl)
    · refine (mem_PhiG P _).mpr ⟨realRoot_mem _ _ k, ?_⟩
      exact realRoot_pos_of_isPos P.group (ambientTorus P) (ambientChamberPoint P) hreg k
        ((TauCeti.mem_posRootsFinset _ _ k).mp hk)
    · obtain ⟨hr, hpos⟩ := (mem_PhiG P β).mp hβ
      obtain ⟨k, hk⟩ := exists_realRoot_eq P.group (ambientTorus P) β hr
      refine ⟨k, ?_, hk⟩
      rw [TauCeti.mem_posRootsFinset]
      by_contra hneg
      have hn : k ∈ TauCeti.negRoots PC bs :=
        (TauCeti.mem_negRoots _ _ k).mpr fun h0 => hneg ((TauCeti.mem_posRoots _ _ k).mpr h0)
      have hp := (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots PC bs k).mpr hn
      have h5 := realRoot_pos_of_isPos P.group (ambientTorus P) (ambientChamberPoint P) hreg _ hp
      have h6 : realRoot P.group (ambientTorus P) (PC.reflectionPerm k k) =
          -realRoot P.group (ambientTorus P) k := by
        refine (realRoot_spec P.group (ambientTorus P) _).right_unique ?_
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        exact (realRoot_spec P.group (ambientTorus P) k).neg
      rw [h6, hk] at h5
      change 0 < -(β (chamberA P)) at h5
      linarith
  rw [hdh, ← hbij]
  have h7 : ((∑ k ∈ TauCeti.posRootsFinset PC bs, realRoot P.group (ambientTorus P) k h : ℝ) : ℂ)
      = 2 := by
    push_cast
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ => hpair k
  exact_mod_cast h7

/-- The sum of the positive roots of `G` is twice an integral weight on periods. -/
theorem sum_PhiG_period (u : torusLie P)
    (h1 : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ n : ℤ, ∑ β ∈ PhiG P, β (toAmbient u) = 2 * (2 * Real.pi * n) := by
  classical
  obtain ⟨d⟩ := exists_fundamentalData P
  let f : Module.Dual ℝ (tA P) → TorusWeight P.group (ambientTorus P) := fun β => β
  let ρG : TorusWeight P.group (ambientTorus P) := ∑ β ∈ PhiG P, f β
  have hρ (w : subgroupLie P.group (ambientTorus P)) : ρG w = ∑ β ∈ PhiG P, β w :=
    LinearMap.sum_apply (PhiG P) f w
  have key : ρG = (2 : ℝ) • ∑ i, d.weight i := by
    refine LinearMap.ext_on_range (InvolutionData.coroot_span P d) fun j => ?_
    rw [hρ, sum_PhiG_coroot d j, LinearMap.smul_apply, LinearMap.sum_apply]
    simp [d.weight_coroot]
  choose n hn using fun i => weight_period (d.vector i) (d.vector_ne i) (d.weight i) u
    (d.vector_eq i (toAmbient u)) h1
  refine ⟨∑ i, n i, ?_⟩
  rw [← hρ, key, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  simp only [hn]
  push_cast
  simp only [Finset.mul_sum]

end Weyl

/-! ### Parity -/

theorem sum_abs_parity {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ p : ℤ, ∑ i ∈ s, |f i| = ∑ i ∈ s, f i + 2 * p := by
  refine ⟨∑ i ∈ s, (|f i| - f i) / 2, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases abs_choice (f i) with h | h <;> rw [h] <;> omega

theorem sum_abs_parity_neg {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ p : ℤ, ∑ i ∈ s, |f i| = -∑ i ∈ s, f i + 2 * p := by
  refine ⟨∑ i ∈ s, (|f i| + f i) / 2, ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases abs_choice (f i) with h | h <;> rw [h] <;> omega

theorem sum_two_pi {ι : Type*} (s : Finset ι) (g : ι → ℝ) (n : ι → ℤ)
    (h : ∀ i ∈ s, g i = 2 * Real.pi * n i) :
    ∑ i ∈ s, g i = 2 * Real.pi * ((∑ i ∈ s, n i : ℤ) : ℝ) ∧
      ∑ i ∈ s, |g i| = 2 * Real.pi * ((∑ i ∈ s, |n i| : ℤ) : ℝ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_congr rfl fun i hi => h i hi, Finset.sum_congr rfl fun i hi => ?_⟩
  rw [h i hi, abs_mul, abs_of_pos hpi]

end RhoIntegrality

open RhoIntegrality

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- **Integrality of `ρ_K - ½ ∑ θ_i` on periods.** For a period `u` of the exponential map of `G`
in `Lie(T_K)` and a spin frame of `𝔭` with rotation speeds `θ_i`,
`ρ_K(u) - ½ ∑ θ_i(u) ∈ 2πℤ`. -/
theorem rhoK_period {X : SymmetricSpace} {P : Presentation X} {r k : ℕ} {θ : Fin r → Weight P}
    {b : Module.Basis ((Fin r × Bool) ⊕ Fin k) ℝ (sigmaEigenspace P (-1))}
    (hθ : IsSpinFrame P θ b) (u : torusLie P)
    (hu : mulInvariantExp (I := model P.group.E) (G := P.group.G) (u : P.group.E) = 1) :
    ∃ n : ℤ, rhoK P u - (1 / 2) * ∑ i, θ i u = 2 * Real.pi * n := by
  classical
  choose a ha using fun α : (positiveRootsK_finite P).toFinset => rootK_period α u hu
  choose t ht using spin_period hθ u hu
  choose c hc using fun β : PhiG P => PhiG_period β.prop u hu
  obtain ⟨N, hN⟩ := sum_PhiG_period u hu
  have hS := sum_abs_roots_eq hθ u
  obtain ⟨eA, eA'⟩ := sum_two_pi Finset.univ (fun α : (positiveRootsK_finite P).toFinset =>
    (α : Weight P) u) a fun α _ => ha α
  obtain ⟨-, eT'⟩ := sum_two_pi Finset.univ (fun i => θ i u) t fun i _ => ht i
  obtain ⟨eT, -⟩ := sum_two_pi Finset.univ (fun i => θ i u) t fun i _ => ht i
  obtain ⟨eC, eC'⟩ := sum_two_pi Finset.univ (fun β : PhiG P => β.val (toAmbient u)) c
    fun β _ => hc β
  rw [Finset.sum_coe_sort (PhiG P) (fun β => β (toAmbient u))] at eC
  rw [Finset.sum_coe_sort (PhiG P) (fun β => |β (toAmbient u)|)] at eC'
  rw [Finset.sum_coe_sort _ (fun α => (α : Weight P) u)] at eA
  rw [Finset.sum_coe_sort _ (fun α => |(α : Weight P) u|)] at eA'
  obtain ⟨p, hp⟩ := sum_abs_parity Finset.univ a
  obtain ⟨q, hq⟩ := sum_abs_parity_neg Finset.univ t
  obtain ⟨s, hs⟩ := sum_abs_parity Finset.univ c
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hS' : ((∑ β, |c β| : ℤ) : ℝ) = ((∑ α, |a α| : ℤ) : ℝ) + ((∑ i, |t i| : ℤ) : ℝ) := by
    apply mul_left_cancel₀ hpi
    rw [mul_add, ← eC', ← eA', ← eT']
    exact hS
  have hN' : ((∑ β, c β : ℤ) : ℝ) = 2 * (N : ℝ) := by
    apply mul_left_cancel₀ hpi
    rw [← eC, hN]
    ring
  have hS'' : (∑ β, |c β| : ℤ) = (∑ α, |a α|) + ∑ i, |t i| := by exact_mod_cast hS'
  have hN'' : (∑ β, c β : ℤ) = 2 * N := by exact_mod_cast hN'
  refine ⟨N + s - p - q, ?_⟩
  have hrho : rhoK P u = (1 / 2) * ∑ α ∈ (positiveRootsK_finite P).toFinset,
      (α : Weight P) u := by
    rw [rhoK, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have hint : (∑ α, a α : ℤ) - ∑ i, t i = 2 * (N + s - p - q) := by omega
  have hint' : ((∑ α, a α : ℤ) : ℝ) - ((∑ i, t i : ℤ) : ℝ) = 2 * ((N + s - p - q : ℤ) : ℝ) := by
    exact_mod_cast hint
  rw [hrho, eA, eT]
  linear_combination Real.pi * hint'

end CartanDetection
