module
public import CartanDetection.OrbitMetric

/-! Assemble the lifted geometry into a presentation. Metric calibration need only be
checked at p on the negative eigenspace: the kernel computation identifies horizontal
vectors, and left translation transports the metric and the orbit differential. -/
@[expose] public section
noncomputable section
open Manifold Function
open scoped Manifold ContDiff Bundle
namespace CartanDetection.SymmetricSpace
variable (X : SymmetricSpace) (p : X.M)
attribute [local instance] IsometryAtlas.charts IsometryAtlas.lieGroup liftedLieGroup
local notation "JG" => IsometryAtlas.I X p
local notation "IX" => model X.E
local notation "V" => CompactLie.E (X.actingGroup p)

theorem neg_of_horizontal {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F) (S : E →L[ℝ] E)
    (hker : ∀ v, D v = 0 ↔ S v = v) (hs : ∀ v, D (S v) = -D v)
    (B : LinearMap.BilinForm ℝ E) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hinv : ∀ v w, B (S v) (S w) = B v w) (v : E) (hv : ∀ u, D u = 0 → B v u = 0) : S v = -v := by
  let w := v + S v
  have hw : D w = 0 := by simp [w,hs]
  have hf := (hker w).mp hw
  have h₁ := hv w hw
  have h₂ := hinv v w
  rw [hf,h₁] at h₂
  have hz : B w w = 0 := calc
    _ = B v w + B (S v) w := LinearMap.congr_fun (B.map_add v (S v)) w
    _ = 0 := by rw [h₁,h₂,add_zero]
  have hw0 : w = 0 := by by_contra hn; exact (hpos w hn).ne' hz
  exact eq_neg_of_add_eq_zero_right hw0

/-- Package a self-model presentation also when the charts were constructed using
a propositionally (rather than definitionally) equal model. -/
def packLift {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    [ChartedSpace E G] {J : ModelWithCorners ℝ E E} (he : J = model E) [LieGroup J ∞ G]
    (s : G ≃* G) (hs : Involutive s) (hsm : ContMDiff J J ∞ s) (q : G → X.M)
    (hq : ContMDiff J IX ∞ q) (honto : Surjective q)
    (hf : ∀ g h, q g = q h ↔ s (g⁻¹*h) = g⁻¹*h) (B : AdMetric J G)
    (hi : ∀ v w, B.form (mfderiv J J s 1 v) (mfderiv J J s 1 w) = B.form v w)
    (hh : ∀ g : G, let D := mfderiv J IX (fun a => q (g*a)) 1;
                    Surjective D ∧ ∀ v w, (∀ u, D u = 0 → B.form v u = 0) →
                      (∀ u, D u = 0 → B.form w u = 0) → B.form v w = inner ℝ (D v) (D w)) :
    Presentation X := by
  subst J
  let A : CompactLie := { E := E, G := G }
  exact { group := A, simplyConnected := inferInstanceAs (SimplyConnectedSpace G),
          sigma := s, invol := hs, sigmaSmooth := hsm, proj := q, projSmooth := hq,
          onto := honto, fiber := hf, B := B.form, symmB := B.symm, posB := B.pos,
          adInvariant := B.inv, sigmaInvariant := hi, horizontalIsometry := hh }

theorem onto_factor {A B : Type} {D : A → B} {q : A → B} {a : B → B}
    (hq : Surjective q) (ha : Surjective a) (h : ∀ v, D v = a (q v)) : Surjective D :=
  (funext h : D = a ∘ q) ▸ ha.comp hq

theorem ker_factor {A B : Type} [Zero B] {D : A → B} {q : A → B} {a : B → B}
    (h : ∀ v, D v = a (q v)) (hz : a 0 = 0) (v : A) (hv : q v = 0) : D v = 0 := by rw [h,hv,hz]

set_option maxHeartbeats 650000 in
/-- A reference metric alone does not suffice: its restriction to the negative
eigenspace must equal the pullback of the specified metric of X. -/
def presentationOfLift (hc : CompactSpace X.liftedGroup) (hf : X.liftedFixed p ≤ X.liftedStabilizer p)
    (B : AdMetric JG X.liftedGroup) (hB : ∀ v w, B.form (X.sigmaD p v) (X.sigmaD p w) = B.form v w)
    (hcal : ∀ v w : V, X.sigmaD p v = -v → X.sigmaD p w = -w →
      B.form v w = inner ℝ (show TangentSpace IX p from X.orbitD p v) (X.orbitD p w)) : Presentation X := by
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.isomComponent := IsometryAtlas.charts X p
  letI : ChartedSpace (X.E × X.stabilizerLieModel p) X.liftedGroup := TauCeti.UniversalCover.instChartedSpace _
  letI : LieGroup JG ∞ X.liftedGroup := X.liftedLieGroup p
  letI : CompactSpace X.liftedGroup := hc
  letI : FiniteDimensional ℝ (X.E × X.stabilizerLieModel p) := (X.actingGroup p).modelFinite
  refine packLift X (G := X.liftedGroup) (J := JG) modelWithCornersSelf_prod.symm
    (X.liftedInvolution p).toMulEquiv (X.liftedInvolution_square p) (X.liftedInvolution_smooth p)
    (X.liftedOrbit p) (X.liftedOrbit_smooth p) (X.liftedOrbit_onto p)
    (fun g h => (X.liftedOrbit_fiber p g h).trans ⟨fun hk => X.liftedStabilizer_le_fixed p hk, fun hk => hf hk⟩)
    B hB ?_
  intro g
  let D : V →L[ℝ] X.E := mfderiv JG IX (fun b => X.liftedOrbit p (g*b)) 1
  have ht := X.translatedOrbit_deriv p g
  have hs := X.translatedOrbit_bijective_factor p g
  constructor
  · exact onto_factor (A := V) (B := X.E) (D := D) (q := X.orbitD p)
      (X.liftedOrbit_deriv_onto p 1) hs.surjective ht
  · intro v w hv hw
    have hn (a : V) (ha : ∀ b, D b = 0 → B.form a b = 0) : X.sigmaD p a = -a := by
      apply neg_of_horizontal (E := V) (F := X.E) (X.orbitD p) (X.sigmaD p) (X.orbitD_eq_zero_iff p)
        (X.orbitD_sigmaD p) B.form B.pos hB a
      intro u hu
      exact ha u (ker_factor (A := V) (B := X.E) (q := X.orbitD p) (D := D)
        ht (mfderiv IX IX g.proj.val p).map_zero u hu)
    exact (hcal v w (hn _ hv) (hn _ hw)).trans (X.translatedOrbit_inner p g v w).symm

end CartanDetection.SymmetricSpace
