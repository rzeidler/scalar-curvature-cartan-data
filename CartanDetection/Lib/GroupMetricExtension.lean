module
public import CartanDetection.Lib.MetricExtension
public import CartanDetection.Lib.OrbitMetric
public import CartanDetection.Lib.WallStabilizer
public import CartanDetection.Lib.TangentExp
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-! Transfer the algebraic metric extension to the connected Lie group.
Differentiate the prescribed form only along the fixed group's exponentials;
then integrate the infinitesimal invariance of the extended form on the full
group. Symmetrization is normalized to preserve the prescribed scale. -/
@[expose] public section
noncomputable section
namespace CartanDetection.MetricExtension
open Module Manifold TauCeti TauCeti.Lie SymmetricSpace
open scoped Manifold ContDiff
variable (U : CompactLie) [PreconnectedSpace U.G]
    (s : ContMDiffMonoidMorphism (model U.E) (model U.E) ∞ U.G U.G)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
local notation "L" => GroupLieAlgebra (model U.E) U.G
local notation "J" => model U.E
local notation "D" => mfderiv (model U.E) (model U.E) s (1 : U.G)

def tangentSigma : L →ₗ⁅ℝ⁆ L :=
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := U.G) BoundarylessManifold.isInteriorPoint
  e.toLieHom.comp ((lieMap s).comp e.symm.toLieHom)

theorem tangentSigma_apply (v : L) : tangentSigma U s v = D v := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := U.G) BoundarylessManifold.isInteriorPoint
  obtain ⟨w,rfl⟩ := e.surjective v
  change e (lieMap s (e.symm (e w))) = _; rw [e.symm_apply_apply]
  exact leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap s w

private theorem adjoint_eq (g : U.G) (v : L) : adjointContinuousLinearMap (I := J) g v = mfderiv J J (fun x => g*x*g⁻¹) 1 v :=
  (adjointContinuousLinearMap_apply g v).trans (DFunLike.congr_fun (mfderiv_congr (I := J) (I' := J) (funext (conjDiffeomorph_apply (I := J) (n := 1) g))) v)

/-- `C` can be degenerate on vertical vectors. Only its restriction to the
minus eigenspace must be positive. -/
theorem extend_group (inv : Function.Involutive s) (B : AdMetric J U.G)
    (hS : ∀ v w : U.E, B.form (D v) (D w) = B.form v w) (C : LinearMap.BilinForm ℝ U.E)
    (hs : C.IsSymm) (hp : ∀ v : U.E, D v = -v → v ≠ 0 → 0 < C v v)
    (hc : ∀ g : U.G, s g = g → ∀ v w : U.E, C (mfderiv J J (fun x => g*x*g⁻¹) 1 v) (mfderiv J J (fun x => g*x*g⁻¹) 1 w) = C v w) :
    ∃ F : AdMetric J U.G, (∀ v w : U.E, F.form (D v) (D w) = F.form v w) ∧
      ∀ v w : U.E, D v = -v → D w = -w → F.form v w = C v w := by
  let S := tangentSigma U s
  let b : LinearMap.BilinForm ℝ L := B.form
  let c : LinearMap.BilinForm ℝ L := C
  let p := pSpace S
  have hinv : Function.Involutive S := by
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := U.G) BoundarylessManifold.isInteriorPoint
    intro x; change e (lieMap s (e.symm (e (lieMap s (e.symm x))))) = x
    rw [e.symm_apply_apply,ToralCartan.lieMap_involutive U s inv,e.apply_symm_apply]
  have hi : b.lieInvariant L := lieInvariant_of_adjoint_invariant (b := b.toContinuousBilinearMap) (fun g y z => by
    change B.form _ _ = B.form _ _; rw [adjoint_eq,adjoint_eq]; exact B.inv g y z)
  have hneg (x : p) : D x.val = -x.val := (tangentSigma_apply U s x.val).symm.trans ((mem_minus S).mp x.prop)
  have hci (k : L) (hk : k ∈ plus S) (x y : p) : c.restrict p (isotropyDer S k hk x) y = -c.restrict p x (isotropyDer S k hk y) := by
    let F := c.toContinuousBilinearMap
    have hd := F.hasDerivAt_tangentAd_mulInvariantExp_smul_zero k x.val y.val
    have eq : (fun t : ℝ => F (tangentAd (I := J) (mulInvariantExp (t • k)) x.val) (tangentAd (I := J) (mulInvariantExp (t • k)) y.val)) = fun _ => c x.val y.val := by
      funext t; let g : U.G := mulInvariantExp (I := J) (t • k)
      have hg : s g = g := by
        refine (map_tangentExp U s (t • k)).trans (congrArg (fun u : U.E => mulInvariantExp (I := J) (G := U.G) u) ?_)
        exact ((D).map_smul t k).trans (congrArg (t • ·) ((tangentSigma_apply U s k).symm.trans ((mem_plus S).mp hk)))
      exact ((congrArg₂ (fun a b : L => c a b) ((tangentAd_apply g _).trans (adjoint_eq U g _)) ((tangentAd_apply g _).trans (adjoint_eq U g _))).trans (hc g hg x.val y.val))
    rw [eq] at hd; have h := hd.unique (hasDerivAt_const 0 (c x.val y.val))
    change c x.val ⁅k,y.val⁆ + c ⁅k,x.val⁆ y.val = 0 at h
    change c ⁅k,x.val⁆ y.val = -c x.val ⁅k,y.val⁆; linarith
  obtain ⟨f,fs,fp,fi,fcal⟩ := extend b ⟨B.symm⟩ B.pos hi S hinv (fun x y => by change b (tangentSigma U s x) (tangentSigma U s y) = _; rw [tangentSigma_apply,tangentSigma_apply]; exact hS x y) (c.restrict p)
    ⟨fun x y => hs.eq _ _⟩ (fun x hx => hp _ (hneg x) (fun e => hx (Subtype.ext e))) hci
  let A : AdMetric J U.G := ⟨f,fs.eq,fp,fun g x y => by
    rw [← adjoint_eq U,← adjoint_eq U]; exact adjoint_invariant_of_lieInvariant (b := f.toContinuousBilinearMap) fi g x y⟩
  have hD (x : U.E) : D (D x) = x := (congrArg₂ (fun (f : U.E → U.E) y => f y) (funext (tangentSigma_apply U s)).symm (tangentSigma_apply U s x).symm).trans (hinv x)
  let A' := A.pull («J» := J) s.toMonoidHom s.contMDiff_toFun (Function.Involutive.injective hD)
  let F : AdMetric J U.G := ⟨(2:ℝ)⁻¹ • (A.form + A'.form),fun v w => congrArg ((2:ℝ)⁻¹ * ·) (congrArg₂ (· + ·) (A.symm _ _) (A'.symm _ _)),
    fun v hv => mul_pos (by norm_num) (add_pos (A.pos _ hv) (A'.pos _ hv)),fun g v w => congrArg ((2:ℝ)⁻¹ * ·) (congrArg₂ (· + ·) (A.inv g v w) (A'.inv g v w))⟩
  refine ⟨F,fun v w => ?_,fun v w hv hw => ?_⟩
  · change (2:ℝ)⁻¹ * (f (D v) (D w) + f (D (D v)) (D (D w))) = (2:ℝ)⁻¹ * (f v w + f (D v) (D w)); rw [hD,hD,add_comm]
  · change (2:ℝ)⁻¹ * (f v w + f (D v) (D w)) = C v w; rw [hv,hw]; have hnn (a b : L) : f (-a) (-b) = f a b := by simp
    have hv' := (mem_minus S).mpr ((tangentSigma_apply U s v).trans hv); have hw' := (mem_minus S).mpr ((tangentSigma_apply U s w).trans hw)
    have he : f v w = C v w := DFunLike.congr_fun (DFunLike.congr_fun fcal ⟨v,hv'⟩) ⟨w,hw'⟩
    calc
      _ = (2:ℝ)⁻¹ * (C v w + C v w) := congrArg ((2:ℝ)⁻¹ * ·) (congrArg₂ (· + ·) he ((hnn v w).trans he))
      _ = _ := by ring

end CartanDetection.MetricExtension
