module
public import CartanDetection.Lib.InvariantDuality
public import CartanDetection.Lib.OddCharacterInvariant
public import CartanDetection.Lib.TopIntegral
public import CartanDetection.Lib.TorusFactor
public import CartanDetection.Lib.FlagIdentity

/-! Classes on `X` represented by invariant forms. They form a subring of the de Rham algebra
containing the Chern–Weil characters and the pulled back odd characters, and a component of such
a class vanishes as soon as it pairs to zero with all invariant classes of complementary
degree. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

/-- A nowhere vanishing closed top form has nonzero integral for every orientation. -/
theorem topInt_of_closedClass_ne_zero (o : Manifold.Orientation I M (Fin (finrank ℝ E))) {k : ℕ}
    (hk : finrank ℝ E = k) (τ : SmoothForm I M ℝ k) (hτ : τ ∈ closedForms I M k)
    (h0 : ∀ x, τ.1 x ≠ 0) : topInt o (DirectSum.of _ k (closedClass τ)) ≠ 0 := by
  subst hk
  obtain ⟨o', ho'⟩ := exists_orientation_integral_ne_zero rfl τ h0
  rw [topInt_of_same]
  exact classIntegral_ne_zero_of_ne_zero o o' (by rwa [classIntegral_closedClass o' hτ])

end General

variable {X : SymmetricSpace} (P : Presentation X)

local notation "IG" => model P.group.E
local notation "IX" => model X.E

/-- The descended form as a smooth form. -/
def descForm {k : ℕ} (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hβ : IsDescending P β) :
    SmoothForm IX X.M ℝ k := ⟨descended P β, (descended_smooth P hβ).mem_smoothBundleForms⟩

/-- The class of a descended form. -/
def descClass {k : ℕ} (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hβ : IsDescending P β) :
    deRhamCohomology IX X.M k := closedClass (descForm P β hβ)

theorem descForm_closed {k : ℕ} (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hβ : IsDescending P β) :
    descForm P β hβ ∈ closedForms IX X.M k := descended_closed_all P hβ

theorem descClass_add {k : ℕ} {β β' : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsDescending P β)
    (hβ' : IsDescending P β') :
    descClass P (β + β') (hβ.add P hβ') = descClass P β hβ + descClass P β' hβ' :=
  (congrArg closedClass (Subtype.ext (descended_add P hβ hβ'))).trans
    (closedClass_add (descForm_closed P β hβ) (descForm_closed P β' hβ'))

theorem descClass_smul {k : ℕ} (c : ℝ) {β : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsDescending P β) :
    descClass P (c • β) (hβ.smul P c) = c • descClass P β hβ :=
  (congrArg closedClass (Subtype.ext (descended_smul P c hβ))).trans
    (closedClass_smul c (descForm_closed P β hβ))

theorem descClass_congr {k : ℕ} {β β' : P.group.E [⋀^Fin k]→L[ℝ] ℝ} (h : β = β')
    (hβ : IsDescending P β) (hβ' : IsDescending P β') : descClass P β hβ = descClass P β' hβ' := by
  subst h
  rfl

theorem descClass_zero {k : ℕ} :
    descClass P (0 : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (IsDescending.zero P) = 0 :=
  (descClass_congr P (zero_smul ℝ (0 : P.group.E [⋀^Fin k]→L[ℝ] ℝ)).symm _
    ((IsDescending.zero P).smul P 0)).trans
    ((descClass_smul P (0 : ℝ) (IsDescending.zero P (k := k))).trans (zero_smul ℝ _))

theorem of_descClass_mul {i j : ℕ} {β : P.group.E [⋀^Fin i]→L[ℝ] ℝ}
    {γ : P.group.E [⋀^Fin j]→L[ℝ] ℝ} (hβ : IsDescending P β) (hγ : IsDescending P γ) :
    DirectSum.of (deRhamCohomology IX X.M) i (descClass P β hβ) *
        DirectSum.of (deRhamCohomology IX X.M) j (descClass P γ hγ) =
      DirectSum.of (deRhamCohomology IX X.M) (i + j)
        (descClass P (β.wedge γ) (hβ.wedge P hγ)) :=
  (of_closedClass_mul (descForm_closed P β hβ) (descForm_closed P γ hγ)).trans
    (congrArg (fun φ => DirectSum.of (deRhamCohomology IX X.M) (i + j) (closedClass φ))
      (descended_wedge P hβ hγ))

/-- Classes all of whose components are classes of descended forms. -/
def invClassesAdd : AddSubgroup (deRhamAlgebra IX X.M) where
  carrier := {a | ∀ k, ∃ (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hβ : IsDescending P β),
    a k = descClass P β hβ}
  zero_mem' k := ⟨0, IsDescending.zero P, (descClass_zero P).symm⟩
  add_mem' {a b} ha hb k := by
    obtain ⟨β, hβ, e⟩ := ha k
    obtain ⟨β', hβ', e'⟩ := hb k
    exact ⟨β + β', hβ.add P hβ', (DirectSum.add_apply a b k).trans
      ((congrArg₂ (fun x y => x + y) e e').trans (descClass_add P hβ hβ').symm)⟩
  neg_mem' {a} ha k := by
    obtain ⟨β, hβ, e⟩ := ha k
    exact ⟨(-1 : ℝ) • β, hβ.smul P (-1), ((rfl : (-a) k = -(a k)).trans
      ((congrArg Neg.neg e).trans (neg_one_smul ℝ _).symm)).trans
        (descClass_smul P (-1) hβ).symm⟩

theorem of_mem_invClassesAdd {n : ℕ} (β : P.group.E [⋀^Fin n]→L[ℝ] ℝ) (hβ : IsDescending P β) :
    DirectSum.of (deRhamCohomology IX X.M) n (descClass P β hβ) ∈ invClassesAdd P := by
  classical
  intro k
  by_cases h : n = k
  · subst h
    exact ⟨β, hβ, DirectSum.of_eq_same _ _⟩
  · exact ⟨0, IsDescending.zero P, (DirectSum.of_eq_of_ne _ _ _ (fun e => h e.symm)).trans
      (descClass_zero P).symm⟩

theorem mul_mem_invClassesAdd {a b : deRhamAlgebra IX X.M} (ha : a ∈ invClassesAdd P)
    (hb : b ∈ invClassesAdd P) : a * b ∈ invClassesAdd P := by
  classical
  rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul_sum]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sum_mem _ fun j _ => ?_
  obtain ⟨β, hβ, e⟩ := ha i
  obtain ⟨γ, hγ, e'⟩ := hb j
  rw [e, e', of_descClass_mul P hβ hγ]
  exact of_mem_invClassesAdd P _ _

/-! ### The unit -/

/-- The constant alternating `0`-map `1`. -/
def unitAlt : P.group.E [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ P.group.E (Fin 0) 1

theorem unitAlt_descending : IsDescending P (unitAlt P) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem descended_unitAlt :
    descended P (unitAlt P) = RoughForm.ofFunction IX (LocallyConstant.const X.M (1 : ℝ)) := by
  funext x
  obtain ⟨g, rfl⟩ := P.onto x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = fun i => mfderiv IG IX P.proj g ((Fin.elim0 : Fin 0 → TangentSpace IG g) i) :=
    funext fun i => i.elim0
  have h := (leftInvariantForm_isBasic P (unitAlt_descending P)).descendedForm_apply_mfderiv
    (fun x => ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
      (P.projection_submersion.surjective_mfderiv (by simp) x)) g Fin.elim0
  rw [RoughForm.ofFunction_apply, hv]
  exact h

theorem one_eq_of_descClass :
    (1 : deRhamAlgebra IX X.M) =
      DirectSum.of (deRhamCohomology IX X.M) 0 (descClass P (unitAlt P) (unitAlt_descending P)) := by
  change DirectSum.of (deRhamCohomology IX X.M) 0 (deRhamCohomology.const IX X.M 1) = _
  rw [deRhamCohomology.const_eq_mk, descClass,
    closedClass_of_mem (descForm_closed P _ (unitAlt_descending P))]
  refine congrArg (fun φ => DirectSum.of (deRhamCohomology IX X.M) 0
    (deRhamCohomology.mk IX 0 φ)) (Subtype.ext (Subtype.ext ?_))
  rw [coe_closedFormsZeroEquiv_symm_apply]
  exact (descended_unitAlt P).symm

/-- The subring of classes represented by invariant forms. -/
def invClasses : Subring (deRhamAlgebra IX X.M) :=
  { invClassesAdd P with
    one_mem' := by
      rw [one_eq_of_descClass P]
      exact of_mem_invClassesAdd P _ _
    mul_mem' := fun ha hb => mul_mem_invClassesAdd P ha hb }

theorem mem_invClasses {a : deRhamAlgebra IX X.M} :
    a ∈ invClasses P ↔ ∀ k, ∃ (β : P.group.E [⋀^Fin k]→L[ℝ] ℝ) (hβ : IsDescending P β),
      a k = descClass P β hβ := Iff.rfl

theorem of_mem_invClasses {n : ℕ} (β : P.group.E [⋀^Fin n]→L[ℝ] ℝ) (hβ : IsDescending P β) :
    DirectSum.of (deRhamCohomology IX X.M) n (descClass P β hβ) ∈ invClasses P :=
  of_mem_invClassesAdd P β hβ

/-! ### Members -/

theorem coverCharacter_mem (W : UnitaryRep (spinCover P).H) :
    coverCharacter P W ∈ invClasses P := by
  refine Subring.sum_mem _ fun k _ => ?_
  have h : roughClass (characterForm P W k) =
      descClass P (characterAlt P W k) (characterAlt_descending P W k) :=
    (roughClass_characterForm P W k).trans
      (closedClass_of_mem (descForm_closed P _ (characterAlt_descending P W k))).symm
  rw [h]
  exact of_mem_invClasses P _ _

theorem cartanPullback_oddCharacter_mem (ρ : UnitaryRep P.group) :
    cartanPullback P (oddCharacter ρ) ∈ invClasses P := by
  rw [cartanPullback_oddCharacter_eq_sum]
  exact Subring.sum_mem _ fun k _ => of_mem_invClasses P _ (cartanOddAlt_descending P ρ k)

theorem detectionClass_mem (D : CartanDatum P) : detectionClass D ∈ invClasses P :=
  Subring.mul_mem _ (Subring.sub_mem _ (coverCharacter_mem P _) (coverCharacter_mem P _))
    (Subring.list_prod_mem _ fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact cartanPullback_oddCharacter_mem P _)

/-! ### Duality -/

/-- A component of an invariant class which pairs to zero with all invariant classes of
complementary degree vanishes. -/
theorem invClass_component_eq_zero (o : Manifold.Orientation IX X.M (Fin (finrank ℝ X.E)))
    {a : deRhamAlgebra IX X.M} (ha : a ∈ invClasses P) (m : ℕ)
    (h : ∀ (j : ℕ) (γ : P.group.E [⋀^Fin j]→L[ℝ] ℝ) (hγ : IsDescending P γ),
      m + j = finrank ℝ X.E →
      topInt o (DirectSum.of (deRhamCohomology IX X.M) m (a m) *
        DirectSum.of (deRhamCohomology IX X.M) j (descClass P γ hγ)) = 0) : a m = 0 := by
  obtain ⟨β, hβ, e⟩ := ha m
  by_cases h0 : β = 0
  · exact e.trans ((descClass_congr P h0 hβ (IsDescending.zero P)).trans (descClass_zero P))
  · exfalso
    obtain ⟨j, γ, hγ, hmj, hne⟩ := exists_dual_descending P hβ h0
    have h1 := h j γ hγ hmj
    rw [e, of_descClass_mul P hβ hγ] at h1
    refine topInt_of_closedClass_ne_zero o hmj.symm (descForm P (β.wedge γ) (hβ.wedge P hγ))
      (descForm_closed P _ _) (fun x => ?_) h1
    have hw := congrArg (fun φ : SmoothForm IX X.M ℝ (m + j) => φ.1 x) (descended_wedge P hβ hγ)
    exact fun hx => hne x (hw.trans hx)

end CartanDetection
