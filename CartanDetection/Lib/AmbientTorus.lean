module
public import CartanDetection.Lib.ConstructionLemmasA

/-! The maximal torus of `G` containing the maximal torus `T_K` of the isotropy group. Its Lie
algebra is the centraliser of `Lie(T_K)`, which is abelian; hence it is the unique maximal torus
containing `T_K`, it is stable under the involution, and the chamber point of `Lie(T_K)` is
regular for the roots of `G`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {X : SymmetricSpace} (P : Presentation X)

local notation "𝔤" => GroupLieAlgebra (model P.group.E) P.group.G

/-- The centraliser of `Lie(T_K)` in `𝔤`, in tangent coordinates at the identity. -/
def torusCentralizer : Submodule ℝ P.group.E where
  carrier := {x | ∀ u ∈ torusLie P, groupBracket P.group u x = 0}
  add_mem' := fun {a b} ha hb u hu => by
    rw [groupBracket_add_right, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => groupBracket_zero_right P u
  smul_mem' := fun c x hx u hu => by
    have h : groupBracket P.group u (c • x) = c • groupBracket P.group u x :=
      lie_smul (L := 𝔤) (M := 𝔤) c u x
    rw [h, hx u hu, smul_zero]

theorem mem_torusCentralizer (x : P.group.E) :
    x ∈ torusCentralizer P ↔ ∀ u ∈ torusLie P, groupBracket P.group u x = 0 := Iff.rfl

theorem torusLie_le_torusCentralizer : torusLie P ≤ torusCentralizer P :=
  fun _ hx u hu => torusLie_abelian P u _ hu hx

theorem subgroupLie_mono (H : CompactLie) {S T : Subgroup H.G} (h : S ≤ T) :
    subgroupLie H S ≤ subgroupLie H T := by
  apply Submodule.span_mono
  rintro v ⟨γ, h0, hm, hs, he⟩
  exact ⟨γ, h0, fun t => h (hm t), hs, he⟩

/-- The tangent coordinates of the Lie algebra of a closed subgroup. -/
theorem lieCoords_mem_subgroupLie_iff (U : CompactLie) (T : Subgroup U.G)
    (hT : IsClosed (T : Set U.G)) (Y : LeftInvariantDerivation (model U.E) U.G) :
    (lieCoords U Y : U.E) ∈ subgroupLie U T ↔ Y ∈ lieSubalgebraOfSubgroup (I := model U.E) T := by
  refine ⟨fun h => ?_, lieCoords_mem_subgroupLie U T hT Y⟩
  obtain ⟨Z, hZ, he⟩ := exists_lieCoords_of_mem_subgroupLie U T hT _ h
  exact (lieCoords U).injective he ▸ hZ

/-- A maximal torus containing `T_K` has Lie algebra the centraliser of `Lie(T_K)`. -/
theorem subgroupLie_eq_torusCentralizer (T : Subgroup P.group.G) (hT : IsMaximalTorus T)
    (hle : isotropyTorus P ≤ T) : subgroupLie P.group T = torusCentralizer P := by
  have hc : IsClosed (T : Set P.group.G) := hT.isTorus.isClosed
  let := hT.isTorus.isMulCommutative
  have hsub : subgroupLie P.group T ≤ torusCentralizer P := by
    intro x hx u hu
    obtain ⟨Y, hY, rfl⟩ := exists_lieCoords_of_mem_subgroupLie P.group T hc x hx
    obtain ⟨Z, hZ, rfl⟩ := exists_lieCoords_of_mem_subgroupLie P.group T hc u
      (subgroupLie_mono P.group hle hu)
    have h := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (I := model P.group.E) hZ hY
    have h2 := (lieCoords P.group).map_lie Z Y
    rw [h, map_zero] at h2
    exact h2.symm
  refine le_antisymm hsub fun x hx => ?_
  obtain ⟨Y, rfl⟩ := (lieCoords P.group).surjective x
  apply lieCoords_mem_subgroupLie P.group T hc
  apply hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero
  intro Z hZ
  apply (lieCoords P.group).injective
  rw [map_zero]
  exact ((lieCoords P.group).map_lie Y Z).trans (torusCentralizer_abelian P _ _ hx
    (hsub (lieCoords_mem_subgroupLie P.group T hc Z hZ)))

/-- The maximal torus of `G` containing `T_K` is unique. -/
theorem maximalTorus_unique_of_isotropyTorus_le (S T : Subgroup P.group.G)
    (hS : IsMaximalTorus S) (hT : IsMaximalTorus T) (hSle : isotropyTorus P ≤ S)
    (hTle : isotropyTorus P ≤ T) : S = T := by
  apply hS.isTorus.eq_of_lieSubalgebraOfSubgroup_eq (I := model P.group.E) hT.isTorus
  ext Y
  rw [← lieCoords_mem_subgroupLie_iff P.group S hS.isTorus.isClosed,
    ← lieCoords_mem_subgroupLie_iff P.group T hT.isTorus.isClosed,
    subgroupLie_eq_torusCentralizer P S hS hSle, subgroupLie_eq_torusCentralizer P T hT hTle]

theorem exists_ambientTorus :
    ∃ T : Subgroup P.group.G, IsMaximalTorus T ∧ isotropyTorus P ≤ T :=
  (isotropyTorus_isTorus P).exists_isMaximalTorus_le (model P.group.E)

/-- The maximal torus of `G` containing the maximal torus of `K`. -/
def ambientTorus : Subgroup P.group.G := (exists_ambientTorus P).choose

theorem ambientTorus_isMaximalTorus : IsMaximalTorus (ambientTorus P) :=
  (exists_ambientTorus P).choose_spec.1

theorem isotropyTorus_le_ambientTorus : isotropyTorus P ≤ ambientTorus P :=
  (exists_ambientTorus P).choose_spec.2

/-- Maximality in the form used by `IsOrderedFundamental`. -/
theorem ambientTorus_maximal : Maximal (fun S : Subgroup P.group.G =>
    IsCompact (S : Set P.group.G) ∧ IsConnected (S : Set P.group.G) ∧ IsMulCommutative S)
    (ambientTorus P) := by
  have h := ambientTorus_isMaximalTorus P
  exact ⟨⟨h.isTorus.isCompact, h.isTorus.isConnected, h.isTorus.isMulCommutative⟩,
    fun S hS hle => (h.eq_of_le ⟨hS.1, hS.2.1, hS.2.2⟩ hle).ge⟩

theorem ambientTorus_eq (T : Subgroup P.group.G) (hT : IsMaximalTorus T)
    (hle : isotropyTorus P ≤ T) : T = ambientTorus P :=
  maximalTorus_unique_of_isotropyTorus_le P T _ hT (ambientTorus_isMaximalTorus P) hle
    (isotropyTorus_le_ambientTorus P)

theorem subgroupLie_ambientTorus : subgroupLie P.group (ambientTorus P) = torusCentralizer P :=
  subgroupLie_eq_torusCentralizer P _ (ambientTorus_isMaximalTorus P)
    (isotropyTorus_le_ambientTorus P)

theorem mem_subgroupLie_ambientTorus (x : P.group.E) :
    x ∈ subgroupLie P.group (ambientTorus P) ↔
      ∀ u ∈ torusLie P, groupBracket P.group u x = 0 := by
  rw [subgroupLie_ambientTorus]; rfl

theorem torusLie_le_ambient : torusLie P ≤ subgroupLie P.group (ambientTorus P) :=
  subgroupLie_mono P.group (isotropyTorus_le_ambientTorus P)

theorem ambientLie_abelian (x y : P.group.E) (hx : x ∈ subgroupLie P.group (ambientTorus P))
    (hy : y ∈ subgroupLie P.group (ambientTorus P)) : groupBracket P.group x y = 0 :=
  torusCentralizer_abelian P x y ((mem_subgroupLie_ambientTorus P x).mp hx)
    ((mem_subgroupLie_ambientTorus P y).mp hy)

theorem map_sigma_ambientTorus : (ambientTorus P).map P.sigma.toMonoidHom = ambientTorus P := by
  have hcont : Continuous P.sigma := P.sigmaSmooth.continuous
  have hsymm : P.sigma.symm = P.sigma := by
    ext g
    exact P.sigma.symm_apply_eq.mpr (P.invol g).symm
  refine ambientTorus_eq P _ ((ambientTorus_isMaximalTorus P).map_mulEquiv P.sigma hcont
    (hsymm ▸ hcont)) fun t ht => ?_
  exact ⟨t, isotropyTorus_le_ambientTorus P ht, isotropyTorus_fixed P ⟨t, ht⟩⟩

theorem sigma_mem_ambientTorus (g : P.group.G) (hg : g ∈ ambientTorus P) :
    P.sigma g ∈ ambientTorus P := by
  rw [← map_sigma_ambientTorus P]
  exact ⟨g, hg, rfl⟩

/-- The centraliser of `Lie(T_K)` is stable under the differential of the involution. -/
theorem dsigma_mem_torusCentralizer (x : P.group.E) (hx : x ∈ torusCentralizer P) :
    dsigma P x ∈ torusCentralizer P := by
  intro u hu
  have h := dsigma_bracket P u x
  rw [(mem_sigmaEigenspace_one P u).mp (torusLie_le P hu), hx u hu, map_zero] at h
  exact h.symm

/-- The chamber point of `Lie(T_K)` as an element of the Lie algebra of the ambient torus. -/
def ambientChamberPoint : subgroupLie P.group (ambientTorus P) :=
  ⟨chamberPoint P, torusLie_le_ambient P (chamberPoint P).prop⟩

/-- The restriction of a root of `G` for the ambient torus to `Lie(T_K)` is a root of `G`
for `T_K`: it does not vanish, since the centraliser of `Lie(T_K)` is abelian. -/
theorem restrict_mem_adjointRoots (α : TorusWeight P.group (ambientTorus P))
    (hα : α ∈ adjointRoots P.group (ambientTorus P) ⊤) :
    α ∘ₗ Submodule.inclusion (torusLie_le_ambient P) ∈
      adjointRoots P.group (isotropyTorus P) ⊤ := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := hα
  refine ⟨fun h0 => hne ?_, x, trivial, y, trivial, hx,
    fun u => hxy (Submodule.inclusion (torusLie_le_ambient P) u)⟩
  have hr (u : torusLie P) : α (Submodule.inclusion (torusLie_le_ambient P) u) = 0 :=
    LinearMap.congr_fun h0 u
  have hxa : x ∈ subgroupLie P.group (ambientTorus P) := by
    rw [mem_subgroupLie_ambientTorus]
    intro u hu
    have h := (hxy (Submodule.inclusion (torusLie_le_ambient P) ⟨u, hu⟩)).1
    rw [hr, zero_smul] at h
    exact h
  have hya : y ∈ subgroupLie P.group (ambientTorus P) := by
    rw [mem_subgroupLie_ambientTorus]
    intro u hu
    have h := (hxy (Submodule.inclusion (torusLie_le_ambient P) ⟨u, hu⟩)).2
    rw [hr, neg_zero, zero_smul] at h
    exact h
  ext v
  have h := (hxy v).2
  rw [ambientLie_abelian P _ _ v.prop hya] at h
  simpa [hx] using h.symm

/-- The chamber point is regular for the roots of `G` with respect to the ambient torus. -/
theorem chamberPoint_regular_ambient (α : TorusWeight P.group (ambientTorus P))
    (hα : α ∈ adjointRoots P.group (ambientTorus P) ⊤) : α (ambientChamberPoint P) ≠ 0 :=
  chamberRegular P _ (restrict_mem_adjointRoots P α hα)

end CartanDetection
