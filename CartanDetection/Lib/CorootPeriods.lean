module
public import CartanDetection.Lib.FundamentalPeriods
public import Mathlib.LinearAlgebra.RootSystem.BaseExists
public import CartanDetection.Lib.NormalizedRoots
public import CartanDetection.Lib.CompactSemisimple

/-! The exponential periods of the simply connected compact group belong to
the integral span of its normalized ordinary coroots. Complex simple-coroot
coordinates of a period are tested by fundamental modules. Normalization then
turns their integral multiples of 2πi into integral coroot coordinates. -/
@[expose] public section
noncomputable section
namespace CartanDetection.ToralCartan
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct
section Algebra
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    [IsLieAbelian H] [H.IsCartanSubalgebra] [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
local notation "PC" => IsKilling.rootSystem (complexSub H)
variable (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L)
local notation "PN" => normalizedSystem H B hs hp hi
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)

theorem root_turns (i : (complexSub H).root) (x : H) :
    (PC).root i (torusReal H x) = ((PN).root' i x : ℂ) * τ := by
  rw [normalized_speed]
  change _ = (((2 * Real.pi)⁻¹ * ((PC).root i (torusReal H x)).im : ℝ) : ℂ) * _
  apply Complex.ext
  · simpa [Complex.mul_re,Complex.mul_im] using root_realPart_zero H B hs hp hi i x
  · simp [Complex.mul_re,Complex.mul_im]; field_simp

theorem coroot_turns (j : (complexSub H).root) : torusReal H ((PN).coroot j) = τ • (PC).coroot j := by
  apply sub_eq_zero.mp
  have hall : torusReal H ((PN).coroot j) - τ • (PC).coroot j ∈ ⨅ i, ((PC).root' i).ker := by
    apply (Submodule.mem_iInf _).mpr
    intro i; apply LinearMap.mem_ker.mpr
    change (PC).root i (_ - _) = _
    rw [map_sub, map_smul,root_turns H B hs hp hi,RootPairing.root'_coroot_eq_pairing,normalized_pairing]
    change (PC).pairing i j * τ - τ * (PC).pairing i j = 0
    ring
  rw [← (PC).rootSpan_dualAnnihilator_map_eq_iInf_ker_root',RootPairing.rootSpan,
    RootPairing.IsRootSystem.span_root_eq_top,Submodule.dualAnnihilator_top,Submodule.map_bot] at hall
  exact hall

end Algebra
variable (U : CompactLie) [SimplyConnectedSpace U.G]
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
variable [FiniteDimensional ℝ (LeftInvariantDerivation (model U.E) U.G)]
    [IsKilling ℂ (ℂ ⊗[ℝ] (LeftInvariantDerivation (model U.E) U.G))]
    (H : LieSubalgebra ℝ (LeftInvariantDerivation (model U.E) U.G)) [IsLieAbelian H] [H.IsCartanSubalgebra]
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation (model U.E) U.G))
    (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant (LeftInvariantDerivation (model U.E) U.G))
local notation "PC" => IsKilling.rootSystem (complexSub H)
local notation "PN" => normalizedSystem H B hs hp hi

set_option maxHeartbeats 1600000 in
theorem period_in_span (x : H) (hx : lieExp x.val = 1) : x ∈ (PN).corootSpan ℤ := by
  classical
  let b := (PC).nonempty_base.some
  have coord (i : b.support) := IrreduciblePeriods.fundamental_period U (complexSub H) b i x.val hx (torusReal H x) rfl
  let k (i : b.support) := (coord i).choose
  let z := ∑ i : b.support, k i • (PN).coroot i
  suffices he : x = z by
    rw [he]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hinj : Function.Injective (torusReal H) := fun a b he => Subtype.ext (by
    simpa using congrArg (fun t : complexSub H => realPart 𝔲 t.val) he)
  apply hinj
  rw [← b.toCoweightBasis.sum_repr (torusReal H x)]
  change _ = torusReal H (∑ i : b.support, k i • (PN).coroot i)
  rw [map_sum]; apply Finset.sum_congr rfl
  intro i _
  rw [(coord i).choose_spec,b.toCoweightBasis_apply,map_zsmul,coroot_turns H B hs hp hi]
  change ((k i : ℂ) * _) • _ = k i • _
  rw [mul_smul,Int.cast_smul_eq_zsmul ℂ]

end CartanDetection.ToralCartan
namespace CartanDetection.Helgason
open Manifold TauCeti TauCeti.Lie LieAlgebra Module ToralCartan TensorProduct
open scoped Manifold ContDiff TensorProduct
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField
local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G

theorem ordinary_periods (x : ToralSpace U s) (hx : lieExp x.val = 1) : x ∈ (ordinaryRoots U s).pairing.corootSpan ℤ := by
  let T := ambientTorus U s
  let H := realTorus U T
  have hT := ambientTorus_maximal U s
  letI := hT.isTorus.isMulCommutative
  letI := torus_isCartan U T hT
  letI : FiniteDimensional ℝ 𝔲 := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  letI : IsKilling ℂ (ℂ ⊗[ℝ] 𝔲) := (isKilling_baseChange_iff ℝ ℂ 𝔲).mpr U.isKilling
  let h := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  exact period_in_span U H h.choose h.choose_spec.1 h.choose_spec.2.1 (lieInvariant_of_isInvariantForm h.choose_spec.2.2) x hx

/-- For the actual compact simply connected group only the polar-wall estimate
remains; the period hypothesis is now a theorem about this group's exponential. -/
theorem fixed_pathConnected_of_ordinary_walls (inv : Function.Involutive s)
    (thin : letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E)
                      (show IsClosed ((fixed U s) : Set U.G) from isClosed_eq s.contMDiff_toFun.continuous continuous_id)
            ThinInCharts (QuotientModel U s) (singularImage (boxPolar U s (ordinaryRoots U s).pairing))) :
    PathConnectedSpace (fixed U s) :=
  fixed_pathConnected_of_ordinary_periods_and_walls U s inv (ordinary_periods U s) thin

end CartanDetection.Helgason
