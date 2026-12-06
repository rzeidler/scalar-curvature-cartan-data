module
public import CartanDetection.Lib.InvariantClasses
public import CartanDetection.Lib.PullbackMul

/-! Bi-invariant forms on a compact connected Lie group `H`: left-invariant forms whose value at
the identity is `Ad(H)`-invariant. They are closed (the symmetry `h ↦ g h⁻¹ g` fixes `g`, has
differential `-1` there and multiplies a bi-invariant `k`-form by `(-1)^k`), and they satisfy
duality: a nonzero one has a bi-invariant Hodge dual such that the wedge vanishes nowhere. The
odd characters of unitary representations are classes of bi-invariant forms. As a consequence,
a map `f : N → H` which is nonzero on top classes is injective on every component of a product
of odd characters. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Left translations and the symmetry `h ↦ g h⁻¹ g` -/

section Basic
variable (H : CompactLie)

local notation "IH" => model H.E

/-- Left translation of tangent vectors at `g` to the identity. -/
def groupToId (g : H.G) : TangentSpace IH g →L[ℝ] H.E :=
  mfderiv IH IH (fun h : H.G => g⁻¹ * h) g

/-- The differential of left translation by `g` at the identity. -/
def groupLeftId (g : H.G) : H.E →L[ℝ] TangentSpace IH g :=
  mfderiv IH IH (fun h : H.G => g * h) 1

theorem groupToId_leftId (g : H.G) (u : H.E) : groupToId H g (groupLeftId H g u) = u := by
  have hl : ContMDiff IH IH ∞ (fun h : H.G => g⁻¹ * h) := contMDiff_const.mul contMDiff_id
  have hl' : ContMDiff IH IH ∞ (fun h : H.G => g * h) := contMDiff_const.mul contMDiff_id
  have h := mfderiv_comp_apply_of_eq (I := IH) (I' := IH) (I'' := IH)
    (g := fun h : H.G => g⁻¹ * h) (f := fun h : H.G => g * h) 1
    (hl.mdifferentiable (by simp) _) (hl'.mdifferentiable (by simp) _) (mul_one g) u
  have he : (fun h : H.G => g⁻¹ * h) ∘ (fun h : H.G => g * h) = id := by
    funext h; simp
  rw [he, mfderiv_id] at h
  exact h.symm

theorem groupToId_injective (g : H.G) : Function.Injective (groupToId H g) :=
  mfderiv_inv_mul_injective g

/-- The symmetry `h ↦ g h⁻¹ g` of `H`, fixing `g`. -/
def groupSym (g h : H.G) : H.G := g * h⁻¹ * g

theorem groupSym_smooth (g : H.G) : ContMDiff IH IH ∞ (groupSym H g) :=
  (contMDiff_const.mul contMDiff_id.inv).mul contMDiff_const

theorem groupSym_self (g : H.G) : groupSym H g g = g := by simp [groupSym]

theorem mfderiv_conj_inv (c : H.G) (v : H.E) :
    mfderiv IH IH (fun x : H.G => c * x⁻¹ * c⁻¹) 1 v = -adG H c v := by
  have h := mfderiv_comp_apply_of_eq (I := IH) (I' := IH) (I'' := IH)
    (g := fun x : H.G => c * x * c⁻¹) (f := fun x : H.G => x⁻¹) 1
    ((conj_smooth H c).mdifferentiable (by simp) _)
    ((contMDiff_inv IH ∞).mdifferentiable (by simp) _) inv_one v
  exact h.trans ((congrArg (adG H c)
    (GroupLieAlgebra.mfderiv_inv_one_apply (I := IH) (G := H.G) v)).trans (map_neg _ _))

/-- The differential of the symmetry in the left trivialization: `-Ad_{g⁻¹h}`. -/
theorem groupToId_groupSym (g h : H.G) (v : TangentSpace IH h) :
    groupToId H (groupSym H g h) (mfderiv IH IH (groupSym H g) h v) =
      -adG H (g⁻¹ * h) (groupToId H h v) := by
  have hl (a : H.G) : ContMDiff IH IH ∞ (fun x : H.G => a⁻¹ * x) :=
    contMDiff_const.mul contMDiff_id
  have hc : ContMDiff IH IH ∞ (fun x : H.G => (g⁻¹ * h) * x⁻¹ * (g⁻¹ * h)⁻¹) :=
    (contMDiff_const.mul contMDiff_id.inv).mul contMDiff_const
  have he : (fun x : H.G => (groupSym H g h)⁻¹ * x) ∘ groupSym H g =
      (fun x : H.G => (g⁻¹ * h) * x⁻¹ * (g⁻¹ * h)⁻¹) ∘ (fun x : H.G => h⁻¹ * x) := by
    funext x
    simp only [Function.comp_apply, groupSym]
    group
  have h1 := mfderiv_comp_apply_of_eq (I := IH) (I' := IH) (I'' := IH)
    (g := fun x : H.G => (groupSym H g h)⁻¹ * x) (f := groupSym H g) h
    ((hl _).mdifferentiable (by simp) _) ((groupSym_smooth H g).mdifferentiable (by simp) _) rfl v
  have h2 := mfderiv_comp_apply_of_eq (I := IH) (I' := IH) (I'' := IH)
    (g := fun x : H.G => (g⁻¹ * h) * x⁻¹ * (g⁻¹ * h)⁻¹) (f := fun x : H.G => h⁻¹ * x) h
    (hc.mdifferentiable (by simp) _) ((hl h).mdifferentiable (by simp) _)
    (inv_mul_cancel h) v
  rw [he] at h1
  exact h1.symm.trans (h2.trans (mfderiv_conj_inv H _ _))

theorem eval_congr_group {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ψ : RoughForm IH H.G F n) {x y : H.G} (h : x = y) (v : Fin n → TangentSpace IH x)
    (w : Fin n → TangentSpace IH y) (hvw : ∀ i, (v i : H.E) = w i) : ψ x v = ψ y w := by
  subst h
  exact congrArg _ (funext hvw)

/-! ### Bi-invariant forms are closed -/

/-- `Ad(H)`-invariance of an alternating map on the Lie algebra. -/
def IsBiInv {k : ℕ} (β : H.E [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ (s : H.G) (a : Fin k → H.E), β (fun i => adG H s (a i)) = β a

/-- The left-invariant form with value `β` at the identity, as a smooth form. -/
def biForm {k : ℕ} (β : H.E [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm IH H.G ℝ k :=
  ⟨leftInvariantForm H β, (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩

/-- A bi-invariant form is closed. -/
theorem biForm_closed {k : ℕ} {β : H.E [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsBiInv H β) :
    biForm H β ∈ closedForms IH H.G k := by
  let αs := biForm H β
  let c : ℝ := (-1 : ℝ) ^ k
  have hc : c * c = 1 := by
    change (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1
    rw [← mul_pow]; simp
  have hα (g : H.G) : SmoothForm.mpullback (groupSym H g) (groupSym_smooth H g) αs = c • αs := by
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback]
    funext h
    ext v
    rw [mpullback_apply]
    change β (fun i => groupToId H (groupSym H g h) (mfderiv IH IH (groupSym H g) h (v i))) =
      c * β (fun i => groupToId H h (v i))
    simp only [groupToId_groupSym]
    have h2 := β.toContinuousMultilinearMap.map_smul_univ (fun _ : Fin k => (-1 : ℝ))
      (fun i => adG H (g⁻¹ * h) (groupToId H h (v i)))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      neg_one_smul] at h2
    exact h2.trans (congrArg (c * ·) (hβ (g⁻¹ * h) (fun i => groupToId H h (v i))))
  let om := mextDerivₗ IH k αs
  have hom' (g : H.G) :
      SmoothForm.mpullback (groupSym H g) (groupSym_smooth H g) om = c • om := by
    rw [← SmoothForm.mextDerivₗ_mpullback, hα, map_smul]
  have hneg (g : H.G) (v : TangentSpace IH g) :
      (mfderiv IH IH (groupSym H g) g v : H.E) = -v := by
    have h1 := groupToId_groupSym H g g v
    rw [inv_mul_cancel, adG_one, ContinuousLinearMap.id_apply] at h1
    have h2 : ∀ (y : H.G), y = g → ∀ x : H.E, groupToId H y x = groupToId H g x := by
      rintro y rfl x; rfl
    apply groupToId_injective H g
    exact (h2 _ (groupSym_self H g) _).symm.trans (h1.trans (map_neg (groupToId H g) v).symm)
  have hzero (g : H.G) (v : Fin (k + 1) → TangentSpace IH g) : om.1 g v = 0 := by
    have e2 : c * om.1 g v =
        om.1 (groupSym H g g) (fun i => mfderiv IH IH (groupSym H g) g (v i)) := by
      have h0 : (c • om).1 g v = c * om.1 g v := rfl
      rw [← h0, ← hom' g, SmoothForm.coe_mpullback]
      exact mpullback_apply (groupSym H g) om.1 g v
    have e4 : om.1 (groupSym H g g) (fun i => mfderiv IH IH (groupSym H g) g (v i)) =
        om.1 g (fun i => -v i) :=
      eval_congr_group H om.1 (groupSym_self H g) _ _ fun i => hneg g (v i)
    have e6 := (om.1 g).toContinuousMultilinearMap.map_smul_univ
      (fun _ : Fin (k + 1) => (-1 : ℝ)) v
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_one_smul, pow_succ,
      smul_eq_mul] at e6
    have e5 : c * om.1 g v = c * -1 * om.1 g v := (e2.trans e4).trans e6
    have e7 : c * (c * om.1 g v) = c * (c * -1 * om.1 g v) := congrArg (c * ·) e5
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc] at e7
    linarith
  have hclosed : αs.IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    apply Subtype.ext
    funext g
    ext v
    exact hzero g v
  exact (mem_closedForms IH αs).mpr ((SmoothForm.isClosed_def αs).mp hclosed)

end Basic

/-! ### The subring of bi-invariant classes -/

section Algebra
variable {H : CompactLie} {k l : ℕ} {β β' : H.E [⋀^Fin k]→L[ℝ] ℝ} {γ : H.E [⋀^Fin l]→L[ℝ] ℝ}

local notation "IH" => model H.E

theorem IsBiInv.zero : IsBiInv H (0 : H.E [⋀^Fin k]→L[ℝ] ℝ) := fun _ _ => rfl

theorem IsBiInv.add (hβ : IsBiInv H β) (hβ' : IsBiInv H β') : IsBiInv H (β + β') :=
  fun s a => congrArg₂ (· + ·) (hβ s a) (hβ' s a)

theorem IsBiInv.smul (c : ℝ) (hβ : IsBiInv H β) : IsBiInv H (c • β) :=
  fun s a => congrArg (c • ·) (hβ s a)

theorem IsBiInv.wedge (hβ : IsBiInv H β) (hγ : IsBiInv H γ) : IsBiInv H (β.wedge γ) := by
  intro s a
  rw [ContinuousAlternatingMap.wedge_def]
  exact pairedWedge_equivariant (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ β γ (adG H s) id id
    (ContinuousLinearMap.id ℝ ℝ) (hβ s) (hγ s) (fun _ _ => rfl) a

/-- The wedge of left-invariant forms on `H` is the left-invariant form of the wedge. -/
theorem leftInvariantForm_wedge_group (β : H.E [⋀^Fin k]→L[ℝ] ℝ)
    (γ : H.E [⋀^Fin l]→L[ℝ] ℝ) :
    RoughForm.wedge (leftInvariantForm H β) (leftInvariantForm H γ) =
      leftInvariantForm H (β.wedge γ) := by
  funext g
  ext v
  rw [RoughForm.wedge_apply]
  change _ = (β.wedge γ) (fun i => groupToId H g (v i))
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  rfl

theorem biForm_wedge (β : H.E [⋀^Fin k]→L[ℝ] ℝ) (γ : H.E [⋀^Fin l]→L[ℝ] ℝ) :
    SmoothForm.wedge (biForm H β) (biForm H γ) = biForm H (β.wedge γ) :=
  Subtype.ext ((SmoothForm.coe_wedge _ _).trans (leftInvariantForm_wedge_group β γ))

variable (H) in
/-- The class of a left-invariant form. -/
def biClass {k : ℕ} (β : H.E [⋀^Fin k]→L[ℝ] ℝ) : deRhamCohomology IH H.G k :=
  closedClass (biForm H β)

theorem biClass_add (hβ : IsBiInv H β) (hβ' : IsBiInv H β') :
    biClass H (β + β') = biClass H β + biClass H β' :=
  (congrArg closedClass (Subtype.ext rfl : biForm H (β + β') = biForm H β + biForm H β')).trans
    (closedClass_add (biForm_closed H hβ) (biForm_closed H hβ'))

theorem biClass_smul (c : ℝ) (hβ : IsBiInv H β) : biClass H (c • β) = c • biClass H β :=
  (congrArg closedClass (Subtype.ext rfl : biForm H (c • β) = c • biForm H β)).trans
    (closedClass_smul c (biForm_closed H hβ))

theorem biClass_zero : biClass H (0 : H.E [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  have h := biClass_smul (0 : ℝ) (IsBiInv.zero (H := H) (k := k))
  simpa only [zero_smul] using h

theorem of_biClass_mul (hβ : IsBiInv H β) (hγ : IsBiInv H γ) :
    DirectSum.of (deRhamCohomology IH H.G) k (biClass H β) *
        DirectSum.of (deRhamCohomology IH H.G) l (biClass H γ) =
      DirectSum.of (deRhamCohomology IH H.G) (k + l) (biClass H (β.wedge γ)) :=
  (of_closedClass_mul (biForm_closed H hβ) (biForm_closed H hγ)).trans
    (congrArg (fun φ => DirectSum.of (deRhamCohomology IH H.G) (k + l) (closedClass φ))
      (biForm_wedge β γ))

variable (H) in
/-- Classes all of whose components are classes of bi-invariant forms. -/
def biClassesAdd : AddSubgroup (deRhamAlgebra IH H.G) where
  carrier := {a | ∀ k, ∃ β : H.E [⋀^Fin k]→L[ℝ] ℝ, IsBiInv H β ∧ a k = biClass H β}
  zero_mem' k := ⟨0, IsBiInv.zero, biClass_zero.symm⟩
  add_mem' {a b} ha hb k := by
    obtain ⟨β, hβ, e⟩ := ha k
    obtain ⟨β', hβ', e'⟩ := hb k
    exact ⟨β + β', hβ.add hβ', (DirectSum.add_apply a b k).trans
      ((congrArg₂ (fun x y => x + y) e e').trans (biClass_add hβ hβ').symm)⟩
  neg_mem' {a} ha k := by
    obtain ⟨β, hβ, e⟩ := ha k
    exact ⟨(-1 : ℝ) • β, hβ.smul (-1), ((rfl : (-a) k = -(a k)).trans
      ((congrArg Neg.neg e).trans (neg_one_smul ℝ _).symm)).trans (biClass_smul (-1) hβ).symm⟩

theorem of_mem_biClassesAdd {n : ℕ} {β : H.E [⋀^Fin n]→L[ℝ] ℝ} (hβ : IsBiInv H β) :
    DirectSum.of (deRhamCohomology IH H.G) n (biClass H β) ∈ biClassesAdd H := by
  classical
  intro k
  by_cases h : n = k
  · subst h
    exact ⟨β, hβ, DirectSum.of_eq_same _ _⟩
  · exact ⟨0, IsBiInv.zero, (DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm)).trans
      biClass_zero.symm⟩

theorem mul_mem_biClassesAdd {a b : deRhamAlgebra IH H.G} (ha : a ∈ biClassesAdd H)
    (hb : b ∈ biClassesAdd H) : a * b ∈ biClassesAdd H := by
  classical
  rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
  obtain ⟨β, hβ, e⟩ := ha i
  obtain ⟨γ, hγ, e'⟩ := hb j
  rw [e, e', of_biClass_mul hβ hγ]
  exact of_mem_biClassesAdd (hβ.wedge hγ)

variable (H) in
/-- The constant alternating `0`-map `1`. -/
def unitAltH : H.E [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ H.E (Fin 0) 1

theorem unitAltH_biInv : IsBiInv H (unitAltH H) := fun _ _ => rfl

theorem one_eq_of_biClass :
    (1 : deRhamAlgebra IH H.G) =
      DirectSum.of (deRhamCohomology IH H.G) 0 (biClass H (unitAltH H)) := by
  change DirectSum.of (deRhamCohomology IH H.G) 0 (deRhamCohomology.const IH H.G 1) = _
  rw [deRhamCohomology.const_eq_mk, biClass, closedClass_of_mem (biForm_closed H unitAltH_biInv)]
  refine congrArg (fun φ => DirectSum.of (deRhamCohomology IH H.G) 0
    (deRhamCohomology.mk IH 0 φ)) (Subtype.ext (Subtype.ext ?_))
  rw [coe_closedFormsZeroEquiv_symm_apply]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [RoughForm.ofFunction_apply]
  rfl

variable (H) in
/-- The subring of classes represented by bi-invariant forms. -/
def biClasses : Subring (deRhamAlgebra IH H.G) :=
  { biClassesAdd H with
    one_mem' := by
      rw [one_eq_of_biClass]
      exact of_mem_biClassesAdd unitAltH_biInv
    mul_mem' := fun ha hb => mul_mem_biClassesAdd ha hb }

theorem of_mem_biClasses {n : ℕ} {β : H.E [⋀^Fin n]→L[ℝ] ℝ} (hβ : IsBiInv H β) :
    DirectSum.of (deRhamCohomology IH H.G) n (biClass H β) ∈ biClasses H :=
  of_mem_biClassesAdd hβ

/-- The odd Chern forms of a unitary representation are bi-invariant forms. -/
theorem oddChernForm_eq_biForm (ρ : UnitaryRep H) (k : ℕ) :
    oddChernForm (I := IH) ⟨ρ.act, ρ.smooth⟩
      ⟨fun g => ρ.act g⁻¹, ρ.smooth.comp (contMDiff_inv _ _)⟩ k = biForm H (oddAlt ρ k) := by
  apply Subtype.ext
  funext g
  ext v
  exact oddChernForm_rep_apply ρ k g v

/-- Odd characters are classes of bi-invariant forms. -/
theorem oddCharacter_mem_biClasses (ρ : UnitaryRep H) : oddCharacter ρ ∈ biClasses H := by
  unfold oddCharacter oddChernClass
  refine Subring.sum_mem _ fun k _ => ?_
  rw [oddChernForm_eq_biForm]
  exact of_mem_biClasses (oddAlt_adG ρ k)

end Algebra

/-! ### The Lie algebra with an `Ad`-invariant inner product -/

section InnerProduct
variable (H : CompactLie)

local notation "IH" => model H.E

theorem exists_adForm : ∃ b : H.E →L[ℝ] H.E →L[ℝ] ℝ, (∀ a c, b a c = b c a) ∧
    (∀ a, a ≠ 0 → 0 < b a a) ∧ ∀ (g : H.G) (a c : H.E), b (adG H g a) (adG H g c) = b a c := by
  obtain ⟨b, hs, hp, hi⟩ :=
    exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IH) (G := H.G)
  refine ⟨b, hs, hp, fun g a c => ?_⟩
  rw [adG_eq_adjoint]
  exact hi g a c

/-- An `Ad`-invariant inner product on the Lie algebra of `H`. -/
def adForm : H.E →L[ℝ] H.E →L[ℝ] ℝ := Classical.choose (exists_adForm H)

theorem adForm_symm (a c : H.E) : adForm H a c = adForm H c a :=
  (Classical.choose_spec (exists_adForm H)).1 a c

theorem adForm_pos (a : H.E) (ha : a ≠ 0) : 0 < adForm H a a :=
  (Classical.choose_spec (exists_adForm H)).2.1 a ha

theorem adForm_inv (g : H.G) (a c : H.E) : adForm H (adG H g a) (adG H g c) = adForm H a c :=
  (Classical.choose_spec (exists_adForm H)).2.2 g a c

/-- The Lie algebra of `H` with the inner product `adForm H`. -/
def LieIP : Type := H.E

/-- The underlying vector of the Lie algebra. -/
def LieIP.val (v : LieIP H) : H.E := v

/-- A vector of the Lie algebra as an element of `LieIP H`. -/
def LieIP.mk (x : H.E) : LieIP H := x

/-- The vector space structure of `LieIP H` (auxiliary). -/
@[reducible] def LieIP.addCommGroup : AddCommGroup (LieIP H) :=
  inferInstanceAs (AddCommGroup H.E)

/-- The vector space structure of `LieIP H` (auxiliary). -/
@[reducible] def LieIP.module : letI := LieIP.addCommGroup H; Module ℝ (LieIP H) :=
  inferInstanceAs (Module ℝ H.E)

/-- The inner product `adForm H` on `LieIP H`. -/
@[reducible] def lieCore : letI := LieIP.addCommGroup H; letI := LieIP.module H
    InnerProductSpace.Core ℝ (LieIP H) :=
  letI := LieIP.addCommGroup H
  letI := LieIP.module H
  { inner := fun v w => adForm H (LieIP.val H v) (LieIP.val H w)
    conj_inner_symm := fun v w => adForm_symm H _ _
    re_inner_nonneg := fun v => by
      change 0 ≤ adForm H (LieIP.val H v) (LieIP.val H v)
      by_cases h : LieIP.val H v = 0
      · rw [h]; simp
      · exact (adForm_pos H _ h).le
    add_left := fun u v w => by
      change adForm H (LieIP.val H u + LieIP.val H v) (LieIP.val H w) = _
      rw [map_add]; rfl
    smul_left := fun u v r => by
      change adForm H (r • LieIP.val H u) (LieIP.val H v) = r * adForm H (LieIP.val H u) _
      rw [map_smul]; rfl
    definite := fun v h => by
      by_contra hv
      exact (adForm_pos H (LieIP.val H v) hv).ne' h }

instance : NormedAddCommGroup (LieIP H) :=
  letI := LieIP.addCommGroup H
  letI := LieIP.module H
  (lieCore H).toNormedAddCommGroup

instance : InnerProductSpace ℝ (LieIP H) :=
  letI := LieIP.addCommGroup H
  letI := LieIP.module H
  InnerProductSpace.ofCore (lieCore H).toCore

instance : FiniteDimensional ℝ (LieIP H) := inferInstanceAs (FiniteDimensional ℝ H.E)

theorem lieIP_inner (v w : LieIP H) :
    inner ℝ v w = adForm H (LieIP.val H v) (LieIP.val H w) := rfl

/-- The identification of the Lie algebra with `LieIP H`. -/
def lieEquiv : H.E ≃ₗ[ℝ] LieIP H where
  toFun := LieIP.mk H
  invFun := LieIP.val H
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `LieIP H → H.E`. -/
def lieToE : LieIP H →L[ℝ] H.E := LinearMap.toContinuousLinearMap (lieEquiv H).symm.toLinearMap

/-- `H.E → LieIP H`. -/
def lieFromE : H.E →L[ℝ] LieIP H := LinearMap.toContinuousLinearMap (lieEquiv H).toLinearMap

@[simp] theorem lieFromE_toE (v : LieIP H) : lieFromE H (lieToE H v) = v := rfl

/-- The adjoint action on `LieIP H`. -/
def lieAdL (g : H.G) : LieIP H →ₗ[ℝ] LieIP H :=
  (lieEquiv H).toLinearMap ∘ₗ (adG H g : H.E →ₗ[ℝ] H.E) ∘ₗ (lieEquiv H).symm.toLinearMap

theorem lieAdL_inner (g : H.G) (v w : LieIP H) :
    inner ℝ (lieAdL H g v) (lieAdL H g w) = inner ℝ v w :=
  adForm_inv H g _ _

theorem lieAdL_det [ConnectedSpace H.G] (g : H.G) : LinearMap.det (lieAdL H g) = 1 :=
  (LinearMap.det_conj _ _).trans (det_adG H g)

/-- The adjoint action on `LieIP H` as a linear isometric equivalence. -/
def lieAdIP (g : H.G) : LieIP H ≃ₗᵢ[ℝ] LieIP H :=
  ((lieAdL H g).isometryOfInner (lieAdL_inner H g)).toLinearIsometryEquiv rfl

theorem lieAdIP_apply (g : H.G) (v : LieIP H) : lieAdIP H g v = lieAdL H g v := rfl

end InnerProduct

/-! ### Duality -/

section Duality
open scoped RealInnerProductSpace
variable {H : CompactLie}

local notation "IH" => model H.E

/-- **Duality for bi-invariant forms**: a nonzero `Ad`-invariant alternating map of degree `m`
has an `Ad`-invariant complement of degree `dim H - m` with nonzero wedge. The complement is the
Hodge star for an `Ad`-invariant inner product. -/
theorem exists_biDual [ConnectedSpace H.G] {m : ℕ} {β : H.E [⋀^Fin m]→L[ℝ] ℝ}
    (hβ : IsBiInv H β) (h0 : β ≠ 0) :
    ∃ (j : ℕ) (γ : H.E [⋀^Fin j]→L[ℝ] ℝ), IsBiInv H γ ∧ m + j = finrank ℝ H.E ∧
      β.wedge γ ≠ 0 := by
  let n := finrank ℝ (LieIP H)
  have : Fact (finrank ℝ (LieIP H) = n) := ⟨rfl⟩
  let βh : LieIP H [⋀^Fin m]→L[ℝ] ℝ := β.compContinuousLinearMap (lieToE H)
  have hfac : β = βh.compContinuousLinearMap (lieFromE H) := by
    ext a
    rfl
  have hβh : βh ≠ 0 := by
    intro h
    apply h0
    rw [hfac, h]
    rfl
  have hmn : m ≤ n := by
    by_contra hlt
    apply hβh
    ext v
    refine βh.toAlternatingMap.map_linearDependent v fun hli => hlt ?_
    simpa using hli.fintype_card_le_finrank
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hmn
  have hkl : m + j = finrank ℝ (LieIP H) := hj.symm
  let o : Orientation ℝ (LieIP H) (Fin n) :=
    (stdOrthonormalBasis ℝ (LieIP H)).toBasis.orientation
  let γh : LieIP H [⋀^Fin j]→L[ℝ] ℝ := o.formHodgeStar hkl βh
  have hinvγ (s : H.G) (v : Fin j → LieIP H) : γh (fun i => lieAdIP H s (v i)) = γh v := by
    have hor : Orientation.map (Fin n) (lieAdIP H s).toLinearEquiv o = o := by
      rw [Orientation.map_eq_iff_det_pos _ _ (by simp [n])]
      have hd : LinearMap.det ((lieAdIP H s).toLinearEquiv : LieIP H →ₗ[ℝ] LieIP H) =
          LinearMap.det (lieAdL H s) := congrArg _ (LinearMap.ext fun _ => rfl)
      rw [hd, lieAdL_det H s]
      exact one_pos
    have h1 := formHodgeStar_comp_isometry o (lieAdIP H s) hor hkl βh
    have h2 : βh.compContinuousLinearMap
        (lieAdIP H s).toLinearIsometry.toContinuousLinearMap = βh := by
      ext w
      exact hβ s (fun i => lieToE H (w i))
    rw [h2] at h1
    exact DFunLike.congr_fun h1 v
  let γ : H.E [⋀^Fin j]→L[ℝ] ℝ := γh.compContinuousLinearMap (lieFromE H)
  have hγ : IsBiInv H γ := fun s a => hinvγ s (fun i => lieFromE H (a i))
  have hwedge : β.wedge γ = (βh.wedge γh).compContinuousLinearMap (lieFromE H) := by
    rw [← wedge_compContinuousLinearMap, ← hfac]
  have hne : β.wedge γ ≠ 0 := by
    intro h
    let b := stdOrthonormalBasis ℝ (LieIP H)
    have h1 := DFunLike.congr_fun (hwedge.symm.trans h)
      (fun i => lieToE H (b (finCongr hkl i)))
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      o.wedge_formHodgeStar_apply hkl βh βh] at h1
    have h3 : ((⇑(lieFromE H) ∘ fun i => (lieToE H) (b (finCongr hkl i))) ∘
        ⇑(finCongr (hkl.trans (Fact.out)).symm)) = b := by
      funext i
      simp
    rw [h3] at h1
    have h1 : alternatingFormInner (LieIP H) m βh βh * o.volumeForm b = 0 := h1
    have h4 : |o.volumeForm b| = 1 := o.abs_volumeForm_apply_of_orthonormal b
    have h5 : alternatingFormInner (LieIP H) m βh βh ≠ 0 :=
      fun h => hβh (alternatingFormInner_self_eq_zero.mp h)
    rcases mul_eq_zero.mp h1 with h6 | h6
    · exact h5 h6
    · rw [h6] at h4
      simp at h4
  exact ⟨j, γ, hγ, hkl.trans (lieEquiv H).finrank_eq.symm, hne⟩

/-- A nonzero alternating map gives a nowhere vanishing left-invariant form. -/
theorem biForm_ne_zero {k : ℕ} {δ : H.E [⋀^Fin k]→L[ℝ] ℝ} (h0 : δ ≠ 0) (g : H.G) :
    (biForm H δ).1 g ≠ 0 := by
  intro h
  apply h0
  ext a
  have h1 := DFunLike.congr_fun h (fun i => groupLeftId H g (a i))
  change δ (fun i => groupToId H g (groupLeftId H g (a i))) = 0 at h1
  simp only [groupToId_leftId] at h1
  exact h1

/-- The class of a nowhere vanishing closed top form on `H` is a nonzero multiple of a unit top
class. -/
theorem exists_unit_of_ne_zero {k : ℕ} (hk : finrank ℝ H.E = k) (τ : SmoothForm IH H.G ℝ k)
    (hτ : τ ∈ closedForms IH H.G k) (h0 : ∀ x, τ.1 x ≠ 0) :
    ∃ (c : ℝ) (u : deRhamCohomology IH H.G H.dim), c ≠ 0 ∧ IsUnitTopClass u ∧
      DirectSum.of (deRhamCohomology IH H.G) k (closedClass τ) =
        c • DirectSum.of (deRhamCohomology IH H.G) H.dim u := by
  subst hk
  obtain ⟨o, ho⟩ := exists_orientation_integral_ne_zero rfl τ h0
  have hc : classIntegral o (closedClass τ) ≠ 0 := by rwa [classIntegral_closedClass o hτ]
  refine ⟨classIntegral o (closedClass τ), _, hc, isUnitTopClass_smul o hc, ?_⟩
  rw [← DirectSum.of_smul, smul_inv_smul₀ hc]

end Duality

variable {H : CompactLie} [ConnectedSpace H.G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N] [T2Space N] [CompactSpace N]

/-- **Injectivity on products of odd characters.** If `f : N → H` has nonzero top integral on the
pullback of every unit top class of `H`, then a component of a product of odd characters which is
killed by `f^*` vanishes. -/
theorem oddProduct_component_eq_zero_of_pullback
    (f : N → H.G) (hf : ContMDiff I' (model H.E) ∞ f)
    (oN : Manifold.Orientation I' N (Fin (finrank ℝ E')))
    (hdeg : ∀ u : deRhamCohomology (model H.E) H.G H.dim, IsUnitTopClass u →
      topInt oN (pullback f hf (DirectSum.of _ H.dim u)) ≠ 0)
    (rs : List (UnitaryRep H)) (m : ℕ)
    (hm : pullback f hf (rs.map oddCharacter).prod m = 0) :
    (rs.map oddCharacter).prod m = 0 := by
  have ha : (rs.map oddCharacter).prod ∈ biClasses H :=
    Subring.list_prod_mem _ fun x hx => by
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp hx
      exact oddCharacter_mem_biClasses ρ
  obtain ⟨β, hβ, e⟩ := ha m
  by_cases h0 : β = 0
  · subst h0
    exact e.trans biClass_zero
  exfalso
  obtain ⟨j, γ, hγ, hmj, hne⟩ := exists_biDual hβ h0
  obtain ⟨c, u, hc, hu, hcu⟩ := exists_unit_of_ne_zero hmj.symm (biForm H (β.wedge γ))
    (biForm_closed H (hβ.wedge hγ)) (biForm_ne_zero hne)
  apply hdeg u hu
  have hm' : deRhamCohomology.map f hf m ((rs.map oddCharacter).prod m) = 0 := hm
  have h1 : pullback f hf (DirectSum.of _ m ((rs.map oddCharacter).prod m)) = 0 := by
    rw [pullback, DirectSum.lmap_of, hm', map_zero]
  have h2 : pullback f hf (DirectSum.of _ (m + j) (biClass H (β.wedge γ))) = 0 := by
    rw [← of_biClass_mul hβ hγ, ← e, pullback_mul, h1, zero_mul]
  have h3 : c • pullback f hf (DirectSum.of _ H.dim u) = 0 := by
    rw [← map_smul, ← hcu]
    exact h2
  have h4 := congrArg (topInt oN) h3
  rw [map_smul, map_zero, smul_eq_mul] at h4
  exact (mul_eq_zero.mp h4).resolve_left hc

end CartanDetection
