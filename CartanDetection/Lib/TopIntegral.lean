module
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import CartanDetection.Lib.OddChernClosed
public import CartanDetection.CharacterClasses

/-! Integration on the top de Rham cohomology of a compact connected oriented boundaryless
manifold: the linear functional `classIntegral`, its injectivity, the resulting
one-dimensionality statements, and the total version `topInt` on the de Rham algebra. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Module DirectSum
open scoped Manifold ContDiff
namespace CartanDetection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-! ### Vanishing above the top degree -/

/-- De Rham classes above the dimension vanish. -/
theorem deRham_eq_zero_of_lt {k : ℕ} (h : finrank ℝ E < k) (x : deRhamCohomology I M k) :
    x = 0 :=
  (subsingleton_deRhamCohomology_of_finrank_lt I M h).elim x 0

theorem of_eq_zero_of_lt {k : ℕ} (h : finrank ℝ E < k) (x : deRhamCohomology I M k) :
    DirectSum.of (deRhamCohomology I M) k x = 0 := by
  rw [deRham_eq_zero_of_lt h x]
  exact map_zero _

/-! ### Integration of top classes -/

section Integral
variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A closed form on a compact manifold, as a compactly supported closed form. -/
def toCompactClosed {k : ℕ} (φ : closedForms I M k) : compactlySupportedClosedForms I M k :=
  ⟨φ.1, (mem_compactlySupportedClosedForms I).mpr
    ⟨by rw [compactlySupportedForms_eq_top]; exact Submodule.mem_top, φ.2⟩⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [ConnectedSpace M] in
theorem toDeRhamCohomology_toCompactClosed {k : ℕ} (φ : closedForms I M k) :
    compactlySupportedDeRhamCohomology.toDeRhamCohomology I M k
      (compactlySupportedDeRhamCohomology.mk I k (toCompactClosed φ)) =
      deRhamCohomology.mk I k φ :=
  compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk I k _

variable (I M) in
/-- Compactly supported and ordinary top cohomology agree on a compact manifold. -/
def compactEquiv (k : ℕ) :
    compactlySupportedDeRhamCohomology I M k ≃ₗ[ℝ] deRhamCohomology I M k :=
  LinearEquiv.ofBijective _
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective
      (I := I) (M := M) k)

/-- Integration of top de Rham classes on a compact oriented boundaryless manifold. -/
def classIntegral (o : Manifold.Orientation I M (Fin (finrank ℝ E))) :
    deRhamCohomology I M (finrank ℝ E) →ₗ[ℝ] ℝ :=
  (compactlySupportedDeRhamCohomology.integral o).comp
    (compactEquiv I M (finrank ℝ E)).symm.toLinearMap

omit [ConnectedSpace M] in
theorem classIntegral_mk (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    (φ : closedForms I M (finrank ℝ E)) :
    classIntegral o (deRhamCohomology.mk I _ φ) = integralTopForm o φ.1.1 := by
  have h : (compactEquiv I M (finrank ℝ E)).symm (deRhamCohomology.mk I _ φ) =
      compactlySupportedDeRhamCohomology.mk I _ (toCompactClosed φ) :=
    (LinearEquiv.symm_apply_eq _).mpr (toDeRhamCohomology_toCompactClosed φ).symm
  change compactlySupportedDeRhamCohomology.integral o
    ((compactEquiv I M (finrank ℝ E)).symm (deRhamCohomology.mk I _ φ)) = _
  rw [h]
  exact compactlySupportedDeRhamCohomology.integral_mk o _

omit [ConnectedSpace M] in
theorem classIntegral_closedClass (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {φ : SmoothForm I M ℝ (finrank ℝ E)} (hφ : φ ∈ closedForms I M (finrank ℝ E)) :
    classIntegral o (closedClass φ) = integralTopForm o φ.1 := by
  rw [closedClass_of_mem hφ]
  exact classIntegral_mk o ⟨φ, hφ⟩

theorem classIntegral_injective (o : Manifold.Orientation I M (Fin (finrank ℝ E))) :
    Function.Injective (classIntegral o) :=
  (compactlySupportedDeRhamCohomology.injective_integral o).comp
    (compactEquiv I M (finrank ℝ E)).symm.injective

theorem classIntegral_surjective (o : Manifold.Orientation I M (Fin (finrank ℝ E))) :
    Function.Surjective (classIntegral o) :=
  (compactlySupportedDeRhamCohomology.bijective_integral o).2.comp
    (compactEquiv I M (finrank ℝ E)).symm.surjective

/-- The top cohomology is one-dimensional. -/
theorem classIntegral_smul_comm (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    (x y : deRhamCohomology I M (finrank ℝ E)) :
    classIntegral o y • x = classIntegral o x • y := by
  apply classIntegral_injective o
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem exists_eq_mul_classIntegral (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    (Λ : deRhamCohomology I M (finrank ℝ E) →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, ∀ x, Λ x = c * classIntegral o x := by
  obtain ⟨x₀, hx₀⟩ := classIntegral_surjective o 1
  refine ⟨Λ x₀, fun x => ?_⟩
  have h : x = classIntegral o x • x₀ := by
    have := classIntegral_smul_comm o x x₀
    rwa [hx₀, one_smul] at this
  conv_lhs => rw [h]
  rw [map_smul, smul_eq_mul, mul_comm]

theorem classIntegral_ne_zero_of_ne_zero (o o' : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {x : deRhamCohomology I M (finrank ℝ E)} (h : classIntegral o' x ≠ 0) :
    classIntegral o x ≠ 0 := by
  intro h0
  apply h
  rw [classIntegral_injective o (h0.trans (map_zero _).symm)]
  exact map_zero _

/-! ### Unit classes -/

omit [ConnectedSpace M] in
theorem isUnitTopClass_smul (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {x : deRhamCohomology I M (finrank ℝ E)} (h : classIntegral o x ≠ 0) :
    IsUnitTopClass ((classIntegral o x)⁻¹ • x) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I (finrank ℝ E) x
  refine ⟨o, (classIntegral o (deRhamCohomology.mk I _ φ))⁻¹ • φ, (map_smul _ _ _).symm, ?_⟩
  rw [← classIntegral_mk o, map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ h]

theorem IsUnitTopClass.classIntegral_ne_zero (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {u : deRhamCohomology I M (finrank ℝ E)} (hu : IsUnitTopClass u) :
    classIntegral o u ≠ 0 := by
  obtain ⟨o', φ, rfl, hφ⟩ := hu
  apply classIntegral_ne_zero_of_ne_zero o o'
  rw [classIntegral_mk o', hφ]
  exact one_ne_zero

/-! ### The total version -/

/-- Integration of the top-degree component of a total de Rham class. -/
def topInt (o : Manifold.Orientation I M (Fin (finrank ℝ E))) : deRhamAlgebra I M →ₗ[ℝ] ℝ :=
  (classIntegral o).comp (DirectSum.component ℝ ℕ (deRhamCohomology I M) (finrank ℝ E))

omit [ConnectedSpace M] in
theorem topInt_apply (o : Manifold.Orientation I M (Fin (finrank ℝ E))) (a : deRhamAlgebra I M) :
    topInt o a = classIntegral o (a (finrank ℝ E)) := rfl

omit [ConnectedSpace M] in
theorem topInt_of_same (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    (x : deRhamCohomology I M (finrank ℝ E)) :
    topInt o (DirectSum.of _ (finrank ℝ E) x) = classIntegral o x := by
  rw [topInt_apply, DirectSum.of_eq_same]

omit [ConnectedSpace M] in
theorem topInt_of_ne (o : Manifold.Orientation I M (Fin (finrank ℝ E))) {k : ℕ}
    (h : k ≠ finrank ℝ E) (x : deRhamCohomology I M k) :
    topInt o (DirectSum.of _ k x) = 0 := by
  rw [topInt_apply, DirectSum.of_eq_of_ne _ _ _ h.symm]
  exact map_zero _

omit [ConnectedSpace M] in
/-- A total class concentrated in the top degree with nonzero integral is a nonzero multiple of
a unit top class. -/
theorem exists_unitTopClass_of_topInt_ne_zero (o : Manifold.Orientation I M (Fin (finrank ℝ E)))
    {a : deRhamAlgebra I M} (ha : ∀ k, k ≠ finrank ℝ E → a k = 0) (h : topInt o a ≠ 0) :
    ∃ (c : ℝ) (u : deRhamCohomology I M (finrank ℝ E)), c ≠ 0 ∧ IsUnitTopClass u ∧
      a = c • DirectSum.of _ (finrank ℝ E) u := by
  have h' : classIntegral o (a (finrank ℝ E)) ≠ 0 := h
  refine ⟨classIntegral o (a (finrank ℝ E)), _, h', isUnitTopClass_smul o h', ?_⟩
  rw [← DirectSum.of_smul, smul_inv_smul₀ h']
  apply DFinsupp.ext
  intro k
  by_cases hk : k = finrank ℝ E
  · subst hk
    exact (DirectSum.of_eq_same _ _).symm
  · rw [ha k hk]
    exact (DirectSum.of_eq_of_ne _ _ _ hk).symm

end Integral

end CartanDetection
