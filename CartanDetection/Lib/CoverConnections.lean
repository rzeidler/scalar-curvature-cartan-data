module
public import CartanDetection.Lib.CharacterForms
public import CartanDetection.Lib.MaurerCartan
public import CartanDetection.Lib.RepDifferential

/-! Two connections on the trivial bundle `G × W` for a module `W` of the covering group `K̂`:
the canonical connection `W_*(pr_𝔨 θ)` of `G → X` and the torus connection `W_*(pr_𝔱 θ)`.

* The curvature of the canonical connection is the left-invariant form `F(x,y) = -W_*([x_𝔭,y_𝔭])`,
  so the Chern–Weil forms of the canonical connection are the forms `characterAlt`.
* The torus connection is diagonal in a basis of weight vectors, so the trace of the powers of
  its curvature is the sum over the weights of the powers of `F_ν = d(iν(pr_𝔱 θ))`.
* Pointwise formulas for the difference of the two connections and its covariant derivative. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module DirectSum
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Left-invariant forms -/

section LeftInvariant
variable {F F₁ F₂ F₃ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The left-invariant smooth form with a given value at the identity. -/
def linv (H : CompactLie) {k : ℕ} (β : H.E [⋀^Fin k]→L[ℝ] F) : SmoothForm (model H.E) H.G F k :=
  ⟨leftInvariantForm H β, (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩

theorem linv_apply (H : CompactLie) {k : ℕ} (β : H.E [⋀^Fin k]→L[ℝ] F) (g : H.G)
    (v : Fin k → TangentSpace (model H.E) g) :
    (linv H β).1 g v =
      β (fun i => mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g (v i)) := rfl

theorem leftOneForm_eq_linv (H : CompactLie) (L : H.E →L[ℝ] F) :
    leftOneForm H L = linv H (ContinuousAlternatingMap.ofSubsingleton ℝ H.E F (0 : Fin 1) L) :=
  rfl

/-- Left-invariant extension commutes with the wedge. -/
theorem wedgeWith_linv (H : CompactLie) {k l : ℕ} (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (α : H.E [⋀^Fin k]→L[ℝ] F₁) (β : H.E [⋀^Fin l]→L[ℝ] F₂) :
    SmoothForm.wedgeWith μ (linv H α) (linv H β) =
      linv H (ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ α β) :=
  Subtype.ext (funext fun g =>
    ((congrFun (SmoothForm.coe_wedgeWith μ (linv H α) (linv H β)) g).trans
      (RoughForm.wedgeWith_apply' μ _ _ g)).trans
      (ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap μ μ.continuous₂ α β _).symm)

/-- Left-invariant extension commutes with coefficient maps. -/
theorem mapCoeff_linv (H : CompactLie) {k : ℕ} (L : F₁ →L[ℝ] F₂) (β : H.E [⋀^Fin k]→L[ℝ] F₁) :
    SmoothForm.mapCoeff L (linv H β) = linv H (L.compContinuousAlternatingMap β) :=
  Subtype.ext (funext fun g => ContinuousAlternatingMap.ext fun v =>
    mapCoeff_apply' L (linv H β) g v)

theorem leftOneForm_comp (H : CompactLie) (L : F₁ →L[ℝ] F₂) (M : H.E →L[ℝ] F₁) :
    leftOneForm H (L ∘L M) = SmoothForm.mapCoeff L (leftOneForm H M) :=
  Subtype.ext (funext fun g => ContinuousAlternatingMap.ext fun v =>
    (mapCoeff_apply' L (leftOneForm H M) g v).symm)

theorem leftOneForm_sub (H : CompactLie) (L L' : H.E →L[ℝ] F) :
    leftOneForm H (L - L') = leftOneForm H L - leftOneForm H L' :=
  Subtype.ext (funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl)

theorem leftOneForm_apply_one (H : CompactLie) (L : H.E →L[ℝ] F) (g : H.G)
    (a : TangentSpace (model H.E) g) :
    (leftOneForm H L).1 g ![a] =
      L (mfderiv (model H.E) (model H.E) (fun h : H.G => g⁻¹ * h) g a) := rfl

end LeftInvariant

section General
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The wedge of two one-forms on an arbitrary pair of tangent vectors. -/
theorem wedgeWith_one_one_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : SmoothForm I M F₁ 1)
    (ψ : SmoothForm I M F₂ 1) (x : M) (v : Fin 2 → TangentSpace I x) :
    (SmoothForm.wedgeWith μ φ ψ).1 x v =
      μ (φ.1 x ![v 0]) (ψ.1 x ![v 1]) - μ (φ.1 x ![v 1]) (ψ.1 x ![v 0]) := by
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  have h := SmoothForm.wedgeWith_apply_one_one μ φ ψ x (v 0) (v 1)
  rw [← hv] at h
  exact h

end General

variable {X : SymmetricSpace} (P : Presentation X) (W : UnitaryRep (spinCover P).H)

local notation "IG" => model P.group.E
local notation "EndW" => W.V →L[ℂ] W.V
local notation "RG" => FormAlg IG P.group.G ℂ

/-! ### The projection to `𝔨` and the Lie algebra action -/

/-- The projection of `𝔤` onto the `+1` eigenspace `𝔨` of `dσ`. -/
def prK : P.group.E →L[ℝ] P.group.E := ContinuousLinearMap.id ℝ P.group.E - tangentProjection P

theorem prK_apply (x : P.group.E) : prK P x = x - tangentProjection P x := rfl

theorem prK_eq (x : P.group.E) : prK P x = (2 : ℝ)⁻¹ • (x + dsigma P x) := by
  rw [prK_apply, tangentProjection_apply]
  module

theorem prK_mem (x : P.group.E) : prK P x ∈ sigmaEigenspace P 1 := by
  rw [mem_sigmaEigenspace_one, prK_eq, map_smul, map_add, dsigma_dsigma, add_comm]

theorem prK_add_tangentProjection (x : P.group.E) : prK P x + tangentProjection P x = x :=
  sub_add_cancel x _

theorem groupBracket_eq_bracketL (x y : P.group.E) :
    groupBracket P.group x y = bracketL P x y := rfl

/-- `pr_𝔨 [x,y] = [x_𝔨,y_𝔨] + [x_𝔭,y_𝔭]`. -/
theorem prK_bracket (x y : P.group.E) :
    prK P (groupBracket P.group x y) =
      groupBracket P.group (prK P x) (prK P y) +
        groupBracket P.group (tangentProjection P x) (tangentProjection P y) := by
  rw [prK_eq, prK_eq, prK_eq, tangentProjection_apply, tangentProjection_apply, dsigma_bracket]
  simp only [groupBracket_eq_bracketL, map_smul, map_add, map_sub,
    _root_.smul_apply, _root_.add_apply, _root_.sub_apply]
  module

/-- The action `W_* ∘ (dq)⁻¹` of `𝔤` (through a linear left inverse of the covering
differential) on the module `W` of the covering group. -/
def coverL : P.group.E →L[ℝ] EndW := repD W ∘L coverInverse P

theorem coverL_apply (x : P.group.E) : coverL P W x = repD W (coverInverse P x) := rfl

/-- On `𝔨` the action `coverL` is a Lie algebra homomorphism. -/
theorem coverL_bracket (a b : P.group.E) (ha : a ∈ sigmaEigenspace P 1)
    (hb : b ∈ sigmaEigenspace P 1) :
    coverL P W (groupBracket P.group a b) =
      coverL P W a * coverL P W b - coverL P W b * coverL P W a := by
  rw [← range_coverD] at ha hb
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  change repD W (coverInverse P (groupBracket P.group (coverD P u) (coverD P v))) =
    repD W (coverInverse P (coverD P u)) * repD W (coverInverse P (coverD P v)) -
      repD W (coverInverse P (coverD P v)) * repD W (coverInverse P (coverD P u))
  rw [← coverD_bracket, coverInverse_coverD, coverInverse_coverD, coverInverse_coverD]
  exact homDifferential_bracket (spinCover P).H W.act W.smooth u v

/-- On `Lie(T_K)` the values of `coverL` commute. -/
theorem coverL_comm (a b : P.group.E) (ha : a ∈ torusLie P) (hb : b ∈ torusLie P) :
    coverL P W a * coverL P W b = coverL P W b * coverL P W a :=
  ContinuousLinearMap.ext fun v => coverRep_comm P W ⟨a, ha⟩ ⟨b, hb⟩ v

theorem curvaturePairing_eq (x y : P.group.E) :
    curvaturePairing P W x y = (-(2 : ℝ)⁻¹) • coverL P W (groupBracket P.group x y) := rfl

/-- The value of `curvature` on a pair: `F(x,y) = -W_*([x_𝔭,y_𝔭])`. -/
theorem curvature_apply (x y : P.group.E) :
    curvature P W ![x, y] =
      -coverL P W (groupBracket P.group (tangentProjection P x) (tangentProjection P y)) := by
  have hs : groupBracket P.group (tangentProjection P y) (tangentProjection P x) =
      -groupBracket P.group (tangentProjection P x) (tangentProjection P y) :=
    (lie_skew (L := GroupLieAlgebra (model P.group.E) P.group.G) (tangentProjection P y)
      (tangentProjection P x)).symm
  have h := ContinuousAlternatingMap.pairedWedge_apply_one_one
    (curvaturePairing P W).continuous₂
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P))
    (ContinuousAlternatingMap.ofSubsingleton ℝ P.group.E P.group.E (0 : Fin 1)
      (tangentProjection P)) x y
  refine h.trans ?_
  change curvaturePairing P W (tangentProjection P x) (tangentProjection P y) -
    curvaturePairing P W (tangentProjection P y) (tangentProjection P x) = _
  rw [curvaturePairing_eq, curvaturePairing_eq, hs, map_neg]
  module

/-- The structure equation of the canonical connection at the identity. -/
theorem curvK_alg (x y : P.group.E) :
    -coverL P W (prK P (groupBracket P.group x y)) +
        (coverL P W (prK P x) * coverL P W (prK P y) -
          coverL P W (prK P y) * coverL P W (prK P x)) =
      curvature P W ![x, y] := by
  rw [curvature_apply, prK_bracket, map_add,
    coverL_bracket P W _ _ (prK_mem P x) (prK_mem P y)]
  abel

/-! ### The two connections -/

/-- The canonical connection of `G → X` on the trivial bundle `G × W`. -/
def connK : SmoothForm IG P.group.G EndW 1 := leftOneForm P.group (coverL P W ∘L prK P)

/-- The torus connection on the trivial bundle `G × W`. -/
def connT : SmoothForm IG P.group.G EndW 1 := leftOneForm P.group (coverL P W ∘L prT P)

theorem connK_apply (g : P.group.G) (v : Fin 1 → TangentSpace IG g) :
    (connK P W).1 g v = coverL P W (prK P (toIdentity P g (v 0))) := rfl

theorem connT_apply (g : P.group.G) (v : Fin 1 → TangentSpace IG g) :
    (connT P W).1 g v = coverL P W (prT P (toIdentity P g (v 0))) := rfl

theorem mcGroup_eq : mcGroup P = leftOneForm P.group (ContinuousLinearMap.id ℝ P.group.E) := rfl

theorem connT_eq_mapCoeff :
    connT P W = SmoothForm.mapCoeff (coverL P W ∘L prT P) (mcGroup P) :=
  leftOneForm_comp P.group (coverL P W ∘L prT P) (ContinuousLinearMap.id ℝ P.group.E)

theorem connK_eq_mapCoeff :
    connK P W = SmoothForm.mapCoeff (coverL P W ∘L prK P) (mcGroup P) :=
  leftOneForm_comp P.group (coverL P W ∘L prK P) (ContinuousLinearMap.id ℝ P.group.E)

/-! ### The curvature of the canonical connection -/

set_option maxHeartbeats 1000000 in
/-- The structure equation of the canonical connection:
`dη + η ∧ η` is the left-invariant extension of `curvature`. -/
theorem curv_connK_form :
    mextDerivₗ IG 1 (connK P W) + SmoothForm.wedgeWith mulR (connK P W) (connK P W) =
      linv P.group (curvature P W) := by
  apply Subtype.ext
  funext g
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : (fun i => toIdentity P g (v i)) = ![toIdentity P g (v 0), toIdentity P g (v 1)] := by
    funext i
    fin_cases i <;> rfl
  have h1 := mextDerivₗ_leftOneForm_apply P.group (coverL P W ∘L prK P) g v
  have h2 := wedgeWith_one_one_apply mulR (connK P W) (connK P W) g v
  have h3 : (linv P.group (curvature P W)).1 g v =
      curvature P W ![toIdentity P g (v 0), toIdentity P g (v 1)] :=
    (linv_apply P.group (curvature P W) g v).trans (congrArg (curvature P W) hv)
  refine ((congrArg₂ (· + ·) h1 h2).trans ?_).trans h3.symm
  exact curvK_alg P W (toIdentity P g (v 0)) (toIdentity P g (v 1))

/-- The curvature of the canonical connection in the total ring. -/
theorem curv_connK :
    GradedDifferential.curv dAlg (conn (connK P W)) = hom 2 (linv P.group (curvature P W)) :=
  ((congrArg₂ (· + ·) (dAlg_hom 1 (connK P W)) (hom_mul_hom (connK P W) (connK P W))).trans
    (hom_add 2 _ _).symm).trans (congrArg (hom 2) (curv_connK_form P W))

theorem linv_curvaturePow_zero :
    linv P.group (curvaturePow P W 0) = (oneForm : SmoothForm IG P.group.G EndW 0) :=
  Subtype.ext (funext fun g => ContinuousAlternatingMap.ext fun v =>
    (oneForm_apply (I := IG) (M := P.group.G) (V := W.V) g v).symm)

/-- The powers of the curvature of the canonical connection are the left-invariant extensions
of the wedge powers of `curvature`. -/
theorem curv_connK_pow (k : ℕ) :
    GradedDifferential.curv dAlg (conn (connK P W)) ^ k =
      hom (2 * k) (linv P.group (curvaturePow P W k)) := by
  induction k with
  | zero => exact (pow_zero _).trans (congrArg (hom 0) (linv_curvaturePow_zero P W)).symm
  | succ k ih =>
    exact (pow_succ _ k).trans ((congrArg₂ (· * ·) ih (curv_connK P W)).trans
      ((hom_mul_hom _ _).trans (congrArg (hom (2 * k + 2))
        (wedgeWith_linv P.group mulR (curvaturePow P W k) (curvature P W)))))

/-- The powers of the curvature of the canonical connection are homogeneous. -/
theorem isHom_curv_connK_pow (k : ℕ) :
    IsHom (k * 2) (GradedDifferential.curv dAlg (conn (connK P W)) ^ k) :=
  (IsHom.curvAlg (connK P W)).pow k

/-- **The Chern–Weil forms of the canonical connection.** The degree `2k` component of the
`k`-th power of the curvature of the canonical connection has trace form the left-invariant
form `characterAlt`. -/
theorem reTrace_curv_connK_pow (k : ℕ) :
    SmoothForm.mapCoeff (reTrace (evenCoefficient k))
        ((GradedDifferential.curv dAlg (conn (connK P W)) ^ k) (2 * k)) =
      ⟨leftInvariantForm P.group (characterAlt P W k),
        (leftInvariantForm_smooth _ _).mem_smoothBundleForms⟩ := by
  have h : (GradedDifferential.curv dAlg (conn (connK P W)) ^ k) (2 * k) =
      linv P.group (curvaturePow P W k) :=
    (congrArg (fun a : FormAlg IG P.group.G W.V => a (2 * k)) (curv_connK_pow P W k)).trans
      (DirectSum.of_eq_same (β := EndForms IG P.group.G W.V) (2 * k) _)
  exact (congrArg (SmoothForm.mapCoeff (reTrace (evenCoefficient k))) h).trans
    (mapCoeff_linv P.group (reTrace (evenCoefficient k)) (curvaturePow P W k))

/-! ### The torus connection through the weights -/

theorem coverL_weight (i : Fin (finrank ℂ W.V)) (u : P.group.E) (hu : u ∈ torusLie P) :
    coverL P W u (coverBasis P W i) =
      (Complex.I * (coverWeights P W i ⟨u, hu⟩ : ℂ)) • coverBasis P W i := by
  have hu' := coverD_coverInverse P u hu
  have hw : coverD P (coverInverse P u) ∈ torusLie P := hu'.symm ▸ hu
  have h := coverWeights_spec P W i (coverInverse P u) hw
  have he : (⟨coverD P (coverInverse P u), hw⟩ : torusLie P) = ⟨u, hu⟩ := Subtype.ext hu'
  rw [he] at h
  exact h

/-- The torus connection is diagonal in the basis of weight vectors. -/
theorem conn_connT_eq_diag :
    conn (connT P W) = diag IG P.group.G (basisProj (coverBasis P W))
      (fun i => weightConn P (coverWeights P W i)) := by
  have hL : ∀ x, (coverL P W ∘L prT P) x =
      ∑ i, (weightCoeff P (coverWeights P W i) x 1) • basisProj (coverBasis P W) i :=
    fun x => eq_sum_basisProj (coverBasis P W) _ _ fun i =>
      (coverL_weight P W i (prT P x) (prT_mem P x)).trans (by rw [weightCoeff_apply])
  exact (congrArg conn (connT_eq_mapCoeff P W)).trans
    (hom_mapCoeff_eq_diag (basisProj (coverBasis P W)) (mcGroup P) _ _ hL)

set_option maxHeartbeats 1000000 in
/-- **The torus connection through the weights.** The trace of the `k`-th power of the curvature
of the torus connection is the sum over the weights `ν` of `W` of `F_ν^k`,
`F_ν = d(iν(pr_𝔱 θ))`. -/
theorem trS_curv_connT_pow (k : ℕ) :
    trS (GradedDifferential.curv dAlg (conn (connT P W)) ^ k) =
      ∑ i, dAlg (weightConn P (coverWeights P W i)) ^ k := by
  rw [conn_connT_eq_diag,
    curv_diag _ (basisProj_mul (coverBasis P W)) (basisProj_sum (coverBasis P W)),
    diag_pow _ (basisProj_mul (coverBasis P W)) (basisProj_sum (coverBasis P W)),
    trS_diag _ (trC_basisProj (coverBasis P W))]
  simp only [curv_weightConn]

/-! ### The torus connection and the difference, pointwise -/

/-- The square of the torus connection vanishes: its values commute. -/
theorem conn_connT_sq : conn (connT P W) * conn (connT P W) = 0 := by
  have h := hom_anticomm_of_commute odd_one odd_one (connT P W) (connT P W) fun g v w =>
    coverL_comm P W _ _ (prT_mem P (toIdentity P g (v 0))) (prT_mem P (toIdentity P g (w 0)))
  exact formAlg_two_torsion_free _ (by
    nth_rewrite 1 [h]
    exact neg_add_cancel _)

/-- The curvature of the torus connection is its exterior derivative. -/
theorem curv_connT :
    GradedDifferential.curv dAlg (conn (connT P W)) = dAlg (conn (connT P W)) := by
  rw [GradedDifferential.curv, conn_connT_sq, add_zero]

theorem curv_connT_eq_hom :
    GradedDifferential.curv dAlg (conn (connT P W)) = hom 2 (mextDerivₗ IG 1 (connT P W)) :=
  (curv_connT P W).trans (dAlg_hom 1 (connT P W))

/-- The curvature of the torus connection on a pair of tangent vectors with left translates
`x, y`: `-W_*(pr_𝔱 [x,y])`. -/
theorem d_connT_apply (g : P.group.G) (v : Fin 2 → TangentSpace IG g) :
    (mextDerivₗ IG 1 (connT P W)).1 g v =
      -coverL P W (prT P (groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1)))) :=
  mextDerivₗ_leftOneForm_apply P.group (coverL P W ∘L prT P) g v

/-- The exterior derivative of the canonical connection on a pair of tangent vectors. -/
theorem d_connK_apply (g : P.group.G) (v : Fin 2 → TangentSpace IG g) :
    (mextDerivₗ IG 1 (connK P W)).1 g v =
      -coverL P W (prK P (groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1)))) :=
  mextDerivₗ_leftOneForm_apply P.group (coverL P W ∘L prK P) g v

/-- The difference `connK - connT` of the canonical and the torus connection. -/
def connDiff : SmoothForm IG P.group.G EndW 1 :=
  leftOneForm P.group (coverL P W ∘L (prK P - prT P))

theorem connDiff_apply (g : P.group.G) (v : Fin 1 → TangentSpace IG g) :
    (connDiff P W).1 g v = coverL P W ((prK P - prT P) (toIdentity P g (v 0))) := rfl

theorem connK_sub_connT : connK P W - connT P W = connDiff P W :=
  ((leftOneForm_sub P.group (coverL P W ∘L prK P) (coverL P W ∘L prT P)).symm).trans
    (congrArg (leftOneForm P.group) (ContinuousLinearMap.comp_sub _ _ _).symm)

theorem conn_connK_eq : conn (connK P W) = conn (connT P W) + conn (connDiff P W) := by
  rw [← hom_add, ← connK_sub_connT]
  congr 1
  abel

/-- The covariant derivative `dβ + η_T ∧ β + β ∧ η_T` of the difference `β = connK - connT`
with respect to the torus connection, as a two-form. -/
def covDiffForm : SmoothForm IG P.group.G EndW 2 :=
  mextDerivₗ IG 1 (connDiff P W) + SmoothForm.wedgeWith mulR (connT P W) (connDiff P W) +
    SmoothForm.wedgeWith mulR (connDiff P W) (connT P W)

theorem covDiff_eq_hom :
    dAlg (conn (connDiff P W)) + conn (connT P W) * conn (connDiff P W) +
        conn (connDiff P W) * conn (connT P W) = hom 2 (covDiffForm P W) :=
  ((congrArg₂ (· + ·) ((congrArg₂ (· + ·) (dAlg_hom 1 (connDiff P W))
    (hom_mul_hom (connT P W) (connDiff P W))).trans (hom_add 2 _ _).symm)
    (hom_mul_hom (connDiff P W) (connT P W))).trans (hom_add 2 _ _).symm)

set_option maxHeartbeats 1000000 in
/-- The covariant derivative of the difference on a pair of tangent vectors with left
translates `x, y`, where `m = pr_𝔨 - pr_𝔱`:
`-W_*(m[x,y]) + [W_*(pr_𝔱 x), W_*(m y)] - [W_*(pr_𝔱 y), W_*(m x)]`. -/
theorem covDiffForm_apply (g : P.group.G) (v : Fin 2 → TangentSpace IG g) :
    (covDiffForm P W).1 g v =
      -coverL P W ((prK P - prT P)
          (groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1)))) +
        (coverL P W (prT P (toIdentity P g (v 0))) *
            coverL P W ((prK P - prT P) (toIdentity P g (v 1))) -
          coverL P W ((prK P - prT P) (toIdentity P g (v 1))) *
            coverL P W (prT P (toIdentity P g (v 0)))) -
        (coverL P W (prT P (toIdentity P g (v 1))) *
            coverL P W ((prK P - prT P) (toIdentity P g (v 0))) -
          coverL P W ((prK P - prT P) (toIdentity P g (v 0))) *
            coverL P W (prT P (toIdentity P g (v 1)))) := by
  have h1 := mextDerivₗ_leftOneForm_apply P.group (coverL P W ∘L (prK P - prT P)) g v
  have h2 := wedgeWith_one_one_apply mulR (connT P W) (connDiff P W) g v
  have h3 := wedgeWith_one_one_apply mulR (connDiff P W) (connT P W) g v
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3).trans ?_
  change -coverL P W ((prK P - prT P)
          (groupBracket P.group (toIdentity P g (v 0)) (toIdentity P g (v 1)))) +
      (coverL P W (prT P (toIdentity P g (v 0))) *
          coverL P W ((prK P - prT P) (toIdentity P g (v 1))) -
        coverL P W (prT P (toIdentity P g (v 1))) *
          coverL P W ((prK P - prT P) (toIdentity P g (v 0)))) +
      (coverL P W ((prK P - prT P) (toIdentity P g (v 0))) *
          coverL P W (prT P (toIdentity P g (v 1))) -
        coverL P W ((prK P - prT P) (toIdentity P g (v 1))) *
          coverL P W (prT P (toIdentity P g (v 0)))) = _
  abel

/-- The curvature of the canonical connection through the torus connection:
`F_K = F_T + (dβ + η_T β + β η_T) + β β`. -/
theorem curv_connK_eq_connT_add :
    GradedDifferential.curv dAlg (conn (connK P W)) =
      GradedDifferential.curv dAlg (conn (connT P W)) + hom 2 (covDiffForm P W) +
        conn (connDiff P W) * conn (connDiff P W) := by
  rw [← covDiff_eq_hom, conn_connK_eq, GradedDifferential.curv, GradedDifferential.curv, map_add]
  noncomm_ring

end CartanDetection
