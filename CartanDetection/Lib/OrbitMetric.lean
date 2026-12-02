module
public import CartanDetection.Lib.ReflectionPoles
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Topology.SeparatedMap

/-! Metric preliminaries for the simply connected acting group. Obtain a positive form
by pulling an adjoint-invariant form back from the compact isometry group and symmetrizing
under the lifted involution. This does not require compactness upstairs. Separately, the
metric *to be extended* from the negative eigenspace is the orbit differential pullback;
left translation transports that prescribed quotient metric without any scale factor. -/
@[expose] public section
noncomputable section
open Manifold TauCeti Lie
open scoped ContDiff Manifold Topology Bundle
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup
local notation "JG" => IsometryAtlas.I X p
local notation "IX" => model X.E
local notation "V" => CompactLie.E (X.actingGroup p)

section Forms
variable {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {L : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace H G] [LieGroup L ∞ G]
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- An invariant form on an acting group, with no requirement on the metric of its orbit. -/
structure AdMetric (L : ModelWithCorners ℝ E H) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] where
  form : LinearMap.BilinForm ℝ E
  symm : ∀ v w, form v w = form w v
  pos : ∀ v, v ≠ 0 → 0 < form v v
  inv : ∀ g : G, ∀ v w, form (mfderiv L L (fun a => g * a * g⁻¹) 1 v)
    (mfderiv L L (fun a => g * a * g⁻¹) 1 w) = form v w

theorem compact_adMetric [CompactSpace G] : Nonempty (AdMetric L G) := by
  obtain ⟨B,hs,hp,hi⟩ := exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := L) (G := G)
  refine ⟨⟨B.toBilinForm,hs,hp,fun g v w => ?_⟩⟩
  have eq : (conjDiffeomorph (I := L) (n := 1) g : G → G) = fun x => g*x*g⁻¹ := funext (conjDiffeomorph_apply g)
  have h (x : E) : (adjointContinuousLinearMap (I := L) g x : E) = mfderiv L L (fun a => g*a*g⁻¹) 1 x :=
    (adjointContinuousLinearMap_apply g x).trans (DFunLike.congr_fun (mfderiv_congr (I := L) (I' := L) eq) x)
  exact (congrArg₂ (fun a c => B a c) (h v).symm (h w).symm).trans (hi g v w)

variable {F K A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [Group A] [TopologicalSpace A] [ChartedSpace K A] [LieGroup J ∞ A]

/-- Pull back an adjoint metric along a locally immersive homomorphism. -/
def AdMetric.pull (b : AdMetric L G) (f : A →* G) (hs : ContMDiff J L ∞ f) (hi : Function.Injective (mfderiv J L f 1)) : AdMetric J A := by
  let := LieGroup.of_le (I := J) (G := A) (by simp : (1 : ℕ∞ω) ≤ ∞)
  let := LieGroup.of_le (I := L) (G := G) (by simp : (1 : ℕ∞ω) ≤ ∞)
  let D : F →ₗ[ℝ] E := (mfderiv J L f 1).toLinearMap
  have h (g : A) (v : F) : D (mfderiv J J (fun x => g*x*g⁻¹) 1 v) =
      mfderiv L L (fun x => f g*x*(f g)⁻¹) 1 (D v) := by
    let c (a : A) : A := g*a*g⁻¹
    let k (x : G) : G := f g*x*(f g)⁻¹
    have hc : ContMDiff J J ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hk : ContMDiff L L ∞ k := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have eq : f ∘ c = k ∘ f := by ext x; simp [c,k]
    have h₁ := mfderiv_comp_apply_of_eq 1 (hs.mdifferentiable (by simp) 1)
      (hc.mdifferentiable (by simp) 1) (show c 1 = 1 by simp [c]) v
    have h₂ := mfderiv_comp_apply_of_eq 1 (hk.mdifferentiable (by simp) 1)
      (hs.mdifferentiable (by simp) 1) f.map_one v
    exact h₁.symm.trans ((DFunLike.congr_fun (mfderiv_congr (I := J) (I' := L) eq) v).trans h₂)
  refine ⟨b.form.comp D D,fun a c => b.symm _ _,fun v hv => b.pos _ (fun hz => hv (hi (hz.trans D.map_zero.symm))),?_⟩
  intro g v w
  change b.form (D _) (D _) = _
  exact (congrArg₂ (fun x y => b.form x y) (h g v) (h g w)).trans (b.inv _ _ _)

omit [FiniteDimensional ℝ E] [T2Space G] in
theorem AdMetric.symmetrize (c : AdMetric L G) (s : G →* G)
    (hs : ContMDiff L L ∞ s) (hss : Function.Involutive s) :
    ∃ B : AdMetric L G, ∀ v w, B.form (mfderiv L L s 1 v) (mfderiv L L s 1 w) = B.form v w := by
  let S : E →L[ℝ] E := mfderiv L L s 1
  have h₂ (v : E) : S (S v) = v := by
    have eq : s ∘ s = id := funext hss
    have h := mfderiv_comp_apply_of_eq 1 (hs.mdifferentiable (by simp) 1)
      (hs.mdifferentiable (by simp) 1) s.map_one v
    have hd : mfderiv L L (s ∘ s) 1 = (ContinuousLinearMap.id ℝ E) :=
      (mfderiv_congr (I := L) (I' := L) eq).trans (mfderiv_id ..)
    exact h.symm.trans (DFunLike.congr_fun hd v)
  let e := c.pull (J := L) s hs (Function.Involutive.injective h₂)
  let B : AdMetric L G :=
    ⟨c.form + e.form,fun v w => congrArg₂ (· + ·) (c.symm v w) (e.symm v w),
     fun v hv => add_pos (c.pos _ hv) (e.pos _ hv),fun g v w => congrArg₂ (· + ·) (c.inv g v w) (e.inv g v w)⟩
  refine ⟨B, fun v w => ?_⟩
  change c.form (S v) (S w) + c.form (S (S v)) (S (S w)) = _
  exact (congrArg (_ + ·) (congrArg₂ (fun a b => c.form a b) (h₂ v) (h₂ w))).trans (add_comm ..)

end Forms

instance : T2Space X.liftedGroup := (UniversalCover.isCoveringMap (1 : X.isomComponent)).t2Space

/-- The compact group downstairs supplies an adjoint metric upstairs. The covering
projection is a local diffeomorphism, so no directions are lost. -/
theorem lifted_adMetric : Nonempty (AdMetric JG X.liftedGroup) := by
  let b := (compact_adMetric (L := JG) (G := X.isomComponent)).some
  exact ⟨b.pull (J := JG) X.endpoint.toMonoidHom (UniversalCover.contMDiff_proj _)
    ((UniversalCover.isLocalDiffeomorph_proj (I := JG)
      (n := ∞) (1 : X.isomComponent) 1).isInvertible_mfderiv (by simp)).bijective.injective⟩

/-- A positive adjoint-invariant, involution-invariant reference metric on the covering
Lie algebra. Its negative-eigenspace restriction need not yet be the prescribed one. -/
theorem exists_lifted_referenceMetric : ∃ B : AdMetric JG X.liftedGroup,
    ∀ v w, B.form (X.sigmaD p v) (X.sigmaD p w) = B.form v w :=
  (X.lifted_adMetric p).some.symmetrize (X.liftedInvolution p).toMonoidHom
    (X.liftedInvolution_smooth p) (X.liftedInvolution_square p)

theorem translatedOrbit_deriv (g : X.liftedGroup) (u : V) :
    (show X.E from mfderiv JG IX (fun b => X.liftedOrbit p (g*b)) 1 u) =
      mfderiv IX IX g.proj.val p (X.orbitD p u) :=
  mfderiv_comp_apply_of_eq 1 (g.proj.val.isometry.contMDiff.mdifferentiable (by simp) p)
    ((X.liftedOrbit_smooth p).mdifferentiable (by simp) 1) (show X.liftedOrbit p 1 = p from rfl) u

theorem translatedOrbit_bijective_factor (g : X.liftedGroup) :
    Function.Bijective (mfderiv IX IX g.proj.val p) := by
  let a := g.proj.val
  let e : X.M ≃ₘ⟮IX,IX⟯ X.M :=
    { toEquiv := a.toEquiv
      contMDiff_toFun := a.isometry.contMDiff
      contMDiff_invFun := a.symm.isometry.contMDiff }
  exact (e.isInvertible_mfderiv (by simp) (x := p)).bijective

/-- Pull back the *given* metric, rather than the auxiliary adjoint metric, by the
left-translated orbit differential. It is independent of the group element. -/
theorem translatedOrbit_inner (g : X.liftedGroup) (v w : V) :
    let f := fun a => X.liftedOrbit p (g*a)
    let D := mfderiv JG IX f 1
    inner ℝ (D v) (D w) = inner ℝ (show TangentSpace IX p from X.orbitD p v) (X.orbitD p w) := by
  let a := g.proj.val
  have h := X.translatedOrbit_deriv p g
  dsimp only
  -- Transport the fibre metric as well as the two tangent vectors.
  have hbase : X.liftedOrbit p (g * 1) = a p := by rw [mul_one]; exact rfl
  have hb (x : X.M) (hx : x = a p) (v' w' : X.E) :
      inner ℝ (show TangentSpace IX x from v') w' = inner ℝ (show TangentSpace IX (a p) from v') w' := hx ▸ rfl
  exact (hb _ hbase _ _).trans <| (congrArg₂ (fun v' w' : TangentSpace IX (a p) => inner ℝ v' w') (h v) (h w)).trans
    (a.isometry.inner_mfderiv (I := IX) (J := IX) p _ _)

end CartanDetection.SymmetricSpace
