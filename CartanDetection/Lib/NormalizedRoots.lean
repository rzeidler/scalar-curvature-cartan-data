module
public import CartanDetection.Lib.RealToralRoots
public import CartanDetection.Lib.PolarBox
public import CartanDetection.Lib.CompactSemisimple

/-! The ordinary crystallographic root system for the actual maximal torus
containing the flat. Its roots evaluate as angular frequencies divided by 2π,
so its coroot lattice is in exponential (rather than infinitesimal weight)
coordinates. This construction does not identify the period lattice. -/
@[expose] public section
noncomputable section
open TauCeti Manifold LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection.ToralCartan
section Algebra
variable {L : Type} [LieRing L] [LieAlgebra ℝ L] (H : LieSubalgebra ℝ L)
    [IsLieAbelian H] [H.IsCartanSubalgebra] [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
local notation "PC" => IsKilling.rootSystem (complexSub H)
local notation "PR" => RootPairing.restrictScalars PC ℝ
variable (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x) (hi : B.lieInvariant L)

def rootCoords := LinearEquiv.ofBijective _ (turns_bijective H B hs hp hi)
local notation "e₁" => rootCoords H B hs hp hi

def corootCoords := (PR).flip.toPerfPair.trans ((e₁).symm.dualMap.trans (Module.evalEquiv ℝ H).symm)
local notation "e₂" => corootCoords H B hs hp hi

def normalizedSystem := (PR).map (Equiv.refl _) e₁ e₂
local notation "PN" => normalizedSystem H B hs hp hi

instance normalized_isRootSystem : (PN).IsRootSystem := by unfold normalizedSystem; infer_instance

theorem normalized_pairing (i j : (complexSub H).root) :
    ((PN).pairing i j : ℂ) = (PC).pairing i j := by
  change ((PR).toLinearMap ((e₁).symm ((e₁) ((PR).root i))) ((e₂).symm ((e₂) ((PR).coroot j))) : ℂ) = _
  simp only [LinearEquiv.symm_apply_apply]
  let := RootPairing.IsValuedIn.trans PC ℝ ℤ
  exact (PC).restrictScalars_pairing ℝ i j

instance normalized_integral : (PN).IsCrystallographic := by
  constructor
  intro i j
  refine ⟨(PC).pairingIn ℤ i j,Complex.ofReal_injective ?_⟩
  rw [normalized_pairing]
  simpa using (PC).algebraMap_pairingIn ℤ i j

/-- In these coordinates root evaluation, not merely the abstract pairing
matrix, has the required normalization. -/
theorem normalized_speed (i : (complexSub H).root) (x : H) : (PN).root' i x = frequency H i x := by
  let y := (e₂).symm x
  have he : (Module.evalEquiv ℝ H) x = (e₁).symm.dualMap ((PR).flip.toPerfPair y) := by
    rw [← (e₂).apply_symm_apply x]; exact (Module.evalEquiv ℝ H).apply_symm_apply _
  have h := LinearMap.congr_fun he (e₁ ((PR).root i))
  change (e₁ ((PR).root i)) x = (PR).toLinearMap ((e₁).symm ((e₁) ((PR).root i))) y at h
  change (PR).toLinearMap ((e₁).symm ((e₁) ((PR).root i))) y = _
  exact h.symm

end Algebra
end CartanDetection.ToralCartan
namespace CartanDetection.Helgason
open ToralCartan TauCeti.Lie
variable (U : CompactLie) [SimplyConnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
local notation "L₀" => LeftInvariantDerivation (model U.E) U.G
attribute [local instance] ContMDiffMul.boundarylessManifold LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Bundle the actual normalized pairing and its two typeclass witnesses. -/
structure ToralSystemData where
  index : Type
  [finite : Finite index]
  pairing : RootPairing index ℝ (Dual ℝ (ToralSpace U s)) (ToralSpace U s)
  [system : pairing.IsRootSystem]
  [crystallographic : pairing.IsCrystallographic]

attribute [instance] ToralSystemData.finite ToralSystemData.system ToralSystemData.crystallographic

def ordinaryRoots : ToralSystemData U s := by
  let T := ambientTorus U s
  let H := realTorus U T
  have hT := ambientTorus_maximal U s
  letI := hT.isTorus.isMulCommutative
  letI := torus_isCartan U T hT
  letI : FiniteDimensional ℝ L₀ := finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  letI : IsKilling ℂ (ℂ ⊗[ℝ] L₀) := (isKilling_baseChange_iff ℝ ℂ L₀).mpr U.isKilling
  let h := exists_isSymm_bilinForm_Ad_invariant (I := model U.E) (G := U.G)
  let B := h.choose
  have ⟨hs,hp,hB⟩ := h.choose_spec
  let hi := lieInvariant_of_isInvariantForm hB
  exact {
    index := (complexSub H).root
    pairing := normalizedSystem H B hs hp hi
    system := normalized_isRootSystem H B hs hp hi
    crystallographic := normalized_integral H B hs hp hi }

/-- The two remaining inputs for the specific, normalized ordinary roots. -/
theorem fixed_pathConnected_of_ordinary_periods_and_walls (inv : Function.Involutive s)
    (periods : ∀ v : ToralSpace U s, lieExp v.val = 1 → v ∈ (ordinaryRoots U s).pairing.corootSpan ℤ)
    (thin : letI := Subgroup.quotientChartedSpaceOfIsClosed (model U.E)
                      (show IsClosed ((fixed U s) : Set U.G) from isClosed_eq s.contMDiff_toFun.continuous continuous_id)
            ThinInCharts (QuotientModel U s) (singularImage (boxPolar U s (ordinaryRoots U s).pairing))) :
    PathConnectedSpace (fixed U s) :=
  fixed_pathConnected_of_periods_and_walls U s (ordinaryRoots U s).pairing inv periods thin

end CartanDetection.Helgason
