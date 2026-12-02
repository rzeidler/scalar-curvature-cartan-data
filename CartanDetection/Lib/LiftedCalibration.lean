module
public import CartanDetection.Lib.GroupMetricExtension
public import CartanDetection.Lib.LiftedFixed
public import CartanDetection.Lib.LiftedPresentation

/-! The metric to extend is the pullback of the actual pointwise Riemannian
metric. Its fixed-group invariance follows by differentiating conjugation on
the orbit: a stabilizer element acts there by the given isometry of X. -/
@[expose] public section
noncomputable section
namespace CartanDetection.SymmetricSpace
open Manifold Function
open scoped Manifold ContDiff Bundle

theorem extend_in_model {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [PreconnectedSpace G] [ChartedSpace E G]
    {J : ModelWithCorners ℝ E E} (he : J = model E) [LieGroup J ∞ G] (s : G ≃* G) (hs : Involutive s) (hsm : ContMDiff J J ∞ s)
    (B : AdMetric J G) (C : LinearMap.BilinForm ℝ E) (cs : C.IsSymm)
    (hb : ∀ v w, B.form (mfderiv J J s 1 v) (mfderiv J J s 1 w) = B.form v w)
    (hp : ∀ v : E, mfderiv J J s 1 v = -v → v ≠ 0 → 0 < C v v)
    (hc : ∀ g : G, s g = g → ∀ v w, C (mfderiv J J (fun x => g*x*g⁻¹) 1 v) (mfderiv J J (fun x => g*x*g⁻¹) 1 w) = C v w) :
    ∃ F : AdMetric J G, (∀ v w, F.form (mfderiv J J s 1 v) (mfderiv J J s 1 w) = F.form v w) ∧
      ∀ v w : E, mfderiv J J s 1 v = -v → mfderiv J J s 1 w = -w → F.form v w = C v w := by
  subst J; let A : CompactLie := { E := E, G := G }
  letI : PreconnectedSpace A.G := inferInstanceAs (PreconnectedSpace G)
  exact MetricExtension.extend_group A ⟨s.toMonoidHom,hsm⟩ hs B hb C cs hp hc

variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup
local notation "JG" => IsometryAtlas.I X p
local notation "IX" => model X.E
local notation "V" => CompactLie.E (X.actingGroup p)

theorem orbit_metric_invariant (g : X.liftedGroup) (hg : X.liftedInvolution p g = g) (v w : V) :
    let A := mfderiv JG JG (fun x => g*x*g⁻¹) 1
    inner ℝ (show TangentSpace IX p from X.orbitD p (A v)) (X.orbitD p (A w)) = inner ℝ (show TangentSpace IX p from X.orbitD p v) (X.orbitD p w) := by
  let c (x : X.liftedGroup) := g*x*g⁻¹
  have hk : g ∈ X.liftedStabilizer p := (X.liftedFixed_eq_stabilizer p).le hg
  have eq : X.liftedOrbit p ∘ c = fun a => X.liftedOrbit p (g*a) := by
    funext a; apply (X.liftedOrbit_fiber p _ _).mpr
    change (g*a*g⁻¹)⁻¹ * (g*a) ∈ X.liftedStabilizer p
    rwa [show (g*a*g⁻¹)⁻¹ * (g*a) = g by group]
  have hc : ContMDiff JG JG ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let D := mfderiv JG IX (fun a => X.liftedOrbit p (g*a)) 1
  have h (z : V) : X.orbitD p (mfderiv JG JG c 1 z) = D z := by
    have hd := mfderiv_comp_apply_of_eq (f := c) (g := X.liftedOrbit p) 1 ((X.liftedOrbit_smooth p).mdifferentiable (by simp) 1) (hc.mdifferentiable (by simp) 1) (show c 1 = 1 by simp [c]) z
    exact hd.symm.trans (DFunLike.congr_fun (mfderiv_congr (I := JG) (I' := IX) eq) z)
  have hb : X.liftedOrbit p (g*1) = p := by rw [mul_one]; exact hk
  have transport (q : X.M) (he : q = p) (a b : X.E) : inner ℝ (show TangentSpace IX p from a) b = inner ℝ (show TangentSpace IX q from a) b := he ▸ rfl
  exact (congrArg₂ (fun a b : TangentSpace IX p => inner ℝ a b) (h v) (h w)).trans ((transport _ hb _ _).trans (X.translatedOrbit_inner p g v w))

/-- The simply connected isometry presentation with the prescribed horizontal metric. -/
def calibratedPresentation : Presentation X := by
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent := IsometryAtlas.charts X p
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.liftedGroup := TauCeti.UniversalCover.instChartedSpace _
  letI : LieGroup JG ∞ X.liftedGroup := X.liftedLieGroup p
  letI : FiniteDimensional ℝ (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelFinite
  let C : LinearMap.BilinForm ℝ V := LinearMap.BilinForm.comp (innerₗ (TangentSpace IX p)) (X.orbitD p).toLinearMap (X.orbitD p).toLinearMap
  let b := X.exists_lifted_referenceMetric p
  have hp (v : V) (hv : X.sigmaD p v = -v) (hn : v ≠ 0) : 0 < C v v := by
    change 0 < inner ℝ (show TangentSpace IX p from X.orbitD p v) (X.orbitD p v)
    apply real_inner_self_pos.mpr
    intro h; apply hn; have eq := (X.orbitD_eq_zero_iff p v).mp h
    have hn' : v = -v := eq.symm.trans hv
    exact (smul_eq_zero.mp ((two_smul ℝ v).trans ((congrArg (fun z : V => z+v) hn').trans (neg_add_cancel v)))).resolve_left (by norm_num)
  let F := extend_in_model (J := JG) modelWithCornersSelf_prod.symm (X.liftedInvolution p).toMulEquiv (X.liftedInvolution_square p) (X.liftedInvolution_smooth p)
    b.choose C ⟨fun v w => real_inner_comm (show TangentSpace IX p from X.orbitD p w) (X.orbitD p v)⟩ b.choose_spec hp (X.orbit_metric_invariant p)
  exact X.presentationOfLift p (X.liftedFixed_eq_stabilizer p).le F.choose F.choose_spec.1 F.choose_spec.2

end CartanDetection.SymmetricSpace
