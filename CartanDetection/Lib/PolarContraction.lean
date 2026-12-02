module
public import TauCeti.AlgebraicTopology.NotSimplyConnected
public import Mathlib.Topology.Homotopy.Path

/-! Endpoint argument for fixed-group connectedness. A regular loop lifts on its open
parameter interval to angular and radial data in a bounded cell. Its angular
coordinate need not have a limit. Compactness of the closed parameter space and
collapse of the entire fibre over the origin suffice for a based contraction. -/
@[expose] public section
noncomputable section
open Set Filter unitInterval
open scoped Topology
namespace CartanDetection.Helgason
variable {A Y : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y] [T2Space Y]

/-- A uniform neighbourhood estimate valid for all lifts and all radial parameters. -/
theorem near_origin {o : Y} (P : C(A,Y)) (R : C(I × A,Y))
    (hf : ∀ a, P a = o → ∀ s, R (s,a) = o) {U : Set Y} (hU : U ∈ 𝓝 o) :
    ∀ᶠ y in 𝓝 o, ∀ a, P a = y → ∀ s, R (s,a) ∈ U := by
  let f (z : I × A) := P z.2
  have hc : Continuous f := P.continuous.comp continuous_snd
  have e := hc.isClosedMap.eventually_nhds_fiber (p := fun z : I × A => R z ∈ U) o (by
    intro z hz
    exact R.continuous.continuousAt (hf z.2 hz z.1 ▸ hU))
  filter_upwards [e] with y hy a ha s
  exact hy (s,a) ha

/-- Contract the loop relative to both endpoints. Values of `b` at the endpoints
can be any lifts of the basepoint; no continuity there is required. -/
theorem loop_contract {o : Y} (P : C(A,Y)) (R : C(I × A,Y))
    (h0 : ∀ a, R (0,a) = o) (h1 : ∀ a, R (1,a) = P a)
    (hf : ∀ a, P a = o → ∀ s, R (s,a) = o)
    (γ : Path o o) (b : I → A) (hb : ∀ t, P (b t) = γ t)
    (hc : ∀ t, t ≠ 0 → t ≠ 1 → ContinuousAt b t) : γ.Homotopic (Path.refl o) := by
  symm
  let F (z : I × I) := R (z.1,b z.2)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.2 = 0 ∨ z.2 = 1
    · have he : γ z.2 = o := hz.elim (fun h => h ▸ γ.source) (fun h => h ▸ γ.target)
      have hFo : F z = o := hf _ ((hb _).trans he) _
      intro U hU
      have hy := (γ.continuous.comp continuous_snd).continuousAt (x := z)
      have e := hy (he ▸ near_origin P R hf (hFo ▸ hU))
      change ∀ᶠ x in 𝓝 z, F x ∈ U
      change ∀ᶠ x in 𝓝 z, ∀ a, P a = γ x.2 → ∀ s, R (s,a) ∈ U at e
      filter_upwards [e] with x hx
      exact hx _ (hb _) _
    · push Not at hz
      exact R.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((hc z.2 hz.1 hz.2).comp continuousAt_snd))
  refine ⟨{ toFun := F, continuous_toFun := hF, map_zero_left := fun t => h0 _,
            map_one_left := fun t => (h1 _).trans (hb t), prop' := ?_ }⟩
  intro s t ht
  rcases ht with h | h
  · subst t; exact hf _ ((hb _).trans γ.source) _
  · change t = 1 at h; subst t; exact hf _ ((hb _).trans γ.target) _

end CartanDetection.Helgason
