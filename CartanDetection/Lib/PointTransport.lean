module
public import CartanDetection.Lib.FundamentalList
public import CartanDetection.Lib.AmbientTorus
public import CartanDetection.Lib.PointPresentation
public import CartanDetection.Lib.SupportBounds
public import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy

/-! Transport of a fundamental datum of a compact simply connected group `H`, for an arbitrary
maximal torus and regular element, to the ambient torus and ambient chamber point of the trivial
presentation of the point by `H`. Conjugation by one element of `H` moves the torus onto the
ambient torus and the regular element into the chamber of the ambient chamber point; the
representations themselves do not change. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection

namespace PointTransport
open FundamentalList RhoIntegrality

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-! ### Transport along the adjoint action -/

section Transport
variable {H : CompactLie}

theorem adG_inv_adG (g : H.G) (x : H.E) : adG H g⁻¹ (adG H g x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← adG_mul, inv_mul_cancel, adG_one]; rfl

theorem adG_adG_inv (g : H.G) (x : H.E) : adG H g (adG H g⁻¹ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← adG_mul, mul_inv_cancel, adG_one]; rfl

theorem act_inv_act (ρ : UnitaryRep H) (g : H.G) (v : ρ.V) : ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem act_ne_zero (ρ : UnitaryRep H) (g : H.G) {v : ρ.V} (hv : v ≠ 0) : ρ.act g v ≠ 0 :=
  fun h0 => hv (by rw [← act_inv_act ρ g v, h0, map_zero])

/-- `dρ(Ad_g x) ρ(g) v = ρ(g) dρ(x) v`. -/
theorem repD_adG_act (ρ : UnitaryRep H) (g : H.G) (x : H.E) (v : ρ.V) :
    repD ρ (adG H g x) (ρ.act g v) = ρ.act g (repD ρ x v) := by
  rw [repD_adG, mul_apply_eq_comp, mul_apply_eq_comp, act_inv_act]

/-- Conjugation by `g` carries the Lie algebra of `S` into that of `T` when it carries `S`
into `T`. -/
theorem adG_mem_subgroupLie {S T : Subgroup H.G} (g : H.G) (hST : ∀ t ∈ S, g * t * g⁻¹ ∈ T)
    {v : H.E} (hv : v ∈ subgroupLie H S) : adG H g v ∈ subgroupLie H T := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨γ, h0, hm, hs, rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨fun t => g * γ t * g⁻¹, by simp [h0], fun t => hST _ (hm t),
      (conj_smooth H g).comp hs, ?_⟩
    have hd : MDifferentiableAt (model H.E) (model H.E) (fun x : H.G => g * x * g⁻¹) (γ 0) :=
      (conj_smooth H g).mdifferentiableAt (by simp)
    have key : mfderiv (model H.E) (model H.E) (fun x : H.G => g * x * g⁻¹) (γ 0) = adG H g := by
      rw [h0]; rfl
    have hc := mfderiv_comp (0 : ℝ) hd (hs.mdifferentiableAt (by simp))
    change mfderiv (model ℝ) (model H.E) ((fun x : H.G => g * x * g⁻¹) ∘ γ) 0 1 = _
    rw [hc, ContinuousLinearMap.comp_apply, key]
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- An adjoint action carrying the Lie algebra of `S` onto that of `T`, as a linear
equivalence. -/
theorem exists_adG_equiv {S T : Subgroup H.G} (g : H.G)
    (h1 : ∀ v ∈ subgroupLie H S, adG H g v ∈ subgroupLie H T)
    (h2 : ∀ v ∈ subgroupLie H T, adG H g⁻¹ v ∈ subgroupLie H S) :
    ∃ e : subgroupLie H S ≃ₗ[ℝ] subgroupLie H T, ∀ u, (e u : H.E) = adG H g u :=
  ⟨{ toFun u := ⟨adG H g (u : H.E), h1 _ u.2⟩
     invFun u := ⟨adG H g⁻¹ (u : H.E), h2 _ u.2⟩
     map_add' u v := Subtype.ext (map_add (adG H g) (u : H.E) v)
     map_smul' c u := Subtype.ext (map_smul (adG H g) c (u : H.E))
     left_inv u := Subtype.ext (adG_inv_adG g (u : H.E))
     right_inv u := Subtype.ext (adG_adG_inv g (u : H.E)) }, fun _ => rfl⟩

variable {T T' : Subgroup H.G} (g : H.G) (e : subgroupLie H T ≃ₗ[ℝ] subgroupLie H T')
  (he : ∀ u, (e u : H.E) = adG H g u)
include he

theorem symm_coe (u : subgroupLie H T') : (e.symm u : H.E) = adG H g⁻¹ u := by
  conv_rhs => rw [← e.apply_symm_apply u, he]
  rw [adG_inv_adG]

theorem coe_eq_adG_symm (u : subgroupLie H T') : (u : H.E) = adG H g (e.symm u) := by
  rw [← he, e.apply_symm_apply]

theorem rotation_transport {α : TorusWeight H T} {x y : H.E} (h : IsRotationPair α x y) :
    IsRotationPair (α ∘ₗ e.symm.toLinearMap) (adG H g x) (adG H g y) := by
  intro u
  obtain ⟨h1, h2⟩ := h (e.symm u)
  rw [coe_eq_adG_symm g e he u, ← adG_bracket, ← adG_bracket, h1, h2, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

theorem root_transport {α : TorusWeight H T} (hα : α ∈ adjointRoots H T ⊤) :
    α ∘ₗ e.symm.toLinearMap ∈ adjointRoots H T' ⊤ := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := hα
  refine ⟨fun h0 => hne (LinearMap.ext fun u => ?_), adG H g x, trivial, adG H g y, trivial,
    fun h0 => hx ?_, rotation_transport g e he hxy⟩
  · simpa using LinearMap.congr_fun h0 (e u)
  · rw [← adG_inv_adG g x, h0, map_zero]

theorem positive_transport {u₀ : subgroupLie H T} {α : TorusWeight H T}
    (hα : α ∈ positiveReal H T u₀) :
    α ∘ₗ e.symm.toLinearMap ∈ positiveReal H T' (e u₀) :=
  ⟨root_transport g e he hα.1, by simpa using hα.2⟩

theorem simple_transport {u₀ : subgroupLie H T} {α : TorusWeight H T}
    (hα : α ∈ simpleReal H T u₀) :
    α ∘ₗ e.symm.toLinearMap ∈ simpleReal H T' (e u₀) := by
  refine ⟨positive_transport g e he hα.1, ?_⟩
  rintro ⟨β, hβ, γ, hγ, hsum⟩
  have hβ' := positive_transport g⁻¹ e.symm (symm_coe g e he) hβ
  have hγ' := positive_transport g⁻¹ e.symm (symm_coe g e he) hγ
  rw [e.symm_apply_apply] at hβ' hγ'
  refine hα.2 ⟨_, hβ', _, hγ', LinearMap.ext fun u => ?_⟩
  simpa using LinearMap.congr_fun hsum (e u)

theorem isCoroot_transport {α : TorusWeight H T} {h : subgroupLie H T} (hh : IsCoroot α h) :
    IsCoroot (α ∘ₗ e.symm.toLinearMap) (e h) := by
  obtain ⟨h2, x, y, hxy, c, hc⟩ := hh
  refine ⟨by simpa using h2, adG H g x, adG H g y, rotation_transport g e he hxy, c, ?_⟩
  rw [he, hc, map_smul, adG_bracket]

theorem vector_transport {ρ : UnitaryRep H} {μ : TorusWeight H T} {v : ρ.V}
    (hv : ∀ u : subgroupLie H T, repD ρ u.val v = (Complex.I * (μ u : ℂ)) • v)
    (u : subgroupLie H T') :
    repD ρ u.val (ρ.act g v) = (Complex.I * ((μ ∘ₗ e.symm.toLinearMap) u : ℂ)) • ρ.act g v := by
  rw [coe_eq_adG_symm g e he u, repD_adG_act, hv, map_smul]
  rfl

theorem repWeight_transport {ρ : UnitaryRep H} {μ : TorusWeight H T}
    (hμ : μ ∈ repWeights T ρ) : μ ∘ₗ e.symm.toLinearMap ∈ repWeights T' ρ := by
  obtain ⟨v, hv0, hv⟩ := hμ
  exact ⟨ρ.act g v, act_ne_zero ρ g hv0, vector_transport g e he hv⟩

/-- A fundamental datum transports along the adjoint action of `g`, with the same
representations. -/
theorem exists_transport {u₀ : subgroupLie H T} (d : FundamentalData H T u₀) :
    ∃ d' : FundamentalData H T' (e u₀), List.ofFn d'.rep = List.ofFn d.rep := by
  have he' := symm_coe g e he
  refine ⟨{
    rank := d.rank
    rep := d.rep
    root j := d.root j ∘ₗ e.symm.toLinearMap
    coroot j := e (d.coroot j)
    weight i := d.weight i ∘ₗ e.symm.toLinearMap
    vector i := (d.rep i).act g (d.vector i)
    root_injective := fun i j h => d.root_injective (LinearMap.ext fun u => by
      simpa using LinearMap.congr_fun h (e u))
    root_mem j := simple_transport g e he (d.root_mem j)
    root_surjective α hα := by
      have h := simple_transport g⁻¹ e.symm he' hα
      rw [e.symm_apply_apply] at h
      obtain ⟨j, hj⟩ := d.root_surjective _ h
      refine ⟨j, LinearMap.ext fun u => ?_⟩
      simpa using LinearMap.congr_fun hj (e.symm u)
    isCoroot j := isCoroot_transport g e he (d.isCoroot j)
    irreducible := d.irreducible
    vector_ne i := act_ne_zero _ g (d.vector_ne i)
    vector_eq i := vector_transport g e he (d.vector_eq i)
    weight_coroot i j := by simpa using d.weight_coroot i j
    weight_sub i ν hν := by
      obtain ⟨f, hf⟩ := d.weight_sub i _ (repWeight_transport g⁻¹ e.symm he' hν)
      refine ⟨f, LinearMap.ext fun u => ?_⟩
      simpa using LinearMap.congr_fun hf (e.symm u) }, rfl⟩

end Transport

/-- A fundamental datum depends on the regular point only through its positive roots. -/
theorem exists_rebase {H : CompactLie} {T : Subgroup H.G} {u₀ u₁ : subgroupLie H T}
    (h : ∀ α ∈ adjointRoots H T ⊤, 0 < α u₀ ↔ 0 < α u₁) (d : FundamentalData H T u₀) :
    ∃ d' : FundamentalData H T u₁, List.ofFn d'.rep = List.ofFn d.rep := by
  have hP : positiveReal H T u₀ = positiveReal H T u₁ :=
    Set.ext fun α => ⟨fun hα => ⟨hα.1, (h α hα.1).mp hα.2⟩, fun hα => ⟨hα.1, (h α hα.1).mpr hα.2⟩⟩
  have hS : simpleReal H T u₀ = simpleReal H T u₁ := by
    simp only [simpleReal, hP]
  exact ⟨{ d with
    root_mem := fun j => hS ▸ d.root_mem j
    root_surjective := fun α hα => d.root_surjective α (hS ▸ hα) }, rfl⟩

/-! ### Moving a regular element into the chamber of the chamber point -/

section Chamber
variable {X : SymmetricSpace} {P : Presentation X}

/-- A variant of `SupportBounds.exists_dominant_conj`: the conjugating element can be chosen to
preserve the Lie algebra of the ambient torus. The proof maximises `⟨Ad_g X, u₀⟩` over the
compact set of such `g` and uses the reflections in the roots of `G`. -/
theorem exists_dominant_normalizing (X : tA P) : ∃ (g : P.group.G) (Y : tA P),
    adG P.group g ((X : BSpace P) : P.group.E) = ((Y : BSpace P) : P.group.E) ∧
      (∀ u ∈ subgroupLie P.group (ambientTorus P),
        adG P.group g u ∈ subgroupLie P.group (ambientTorus P)) ∧
      ∀ β ∈ PhiG P, 0 ≤ β Y := by
  let x : P.group.E := ((X : BSpace P) : P.group.E)
  let A := subgroupLie P.group (ambientTorus P)
  let S : Set P.group.G := {g | ∀ u ∈ A, adG P.group g u ∈ A}
  have hS : IsClosed S := by
    have e : S = ⋂ u ∈ A, {g | adG P.group g u ∈ A} := by
      ext g; simp [S]
    rw [e]
    exact isClosed_biInter fun u _ => (Submodule.isClosed_of_finiteDimensional A).preimage
      ((continuous_adG P.group).clm_apply continuous_const)
  have h1 : (1 : P.group.G) ∈ S := fun u hu => by rw [adG_one]; exact hu
  have hcont : Continuous fun g : P.group.G => adG P.group g x :=
    (continuous_adG P.group).clm_apply continuous_const
  let u₀ : P.group.E := ((chamberA P : BSpace P) : P.group.E)
  let ψ : P.group.E →ₗ[ℝ] ℝ := (metricForm P).flip u₀
  let f : P.group.G → ℝ := fun g => ψ (adG P.group g x)
  have hf : Continuous f := (LinearMap.continuous_of_finiteDimensional ψ).comp hcont
  obtain ⟨g, hgS, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨1, h1⟩ hf.continuousOn
  let Y : tA P := ⟨adG P.group g x, hgS x X.2⟩
  refine ⟨g, Y, rfl, hgS, fun β hβ => ?_⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨hr, hβ0⟩ := (mem_PhiG P β).mp hβ
  obtain ⟨n, h, hinner, hpos, hrefl⟩ := SupportBounds.exists_ambient_reflection β hr
  have hY : adG P.group (n * g) x = ((Y : BSpace P) : P.group.E) -
      (2 * β Y / β h) • ((h : BSpace P) : P.group.E) := by
    rw [adG_mul, ContinuousLinearMap.comp_apply]
    exact hrefl Y
  have hmem : n * g ∈ S := by
    intro u hu
    have e := hrefl ⟨adG P.group g u, hgS u hu⟩
    change adG P.group n (adG P.group g u) = _ at e
    rw [adG_mul, ContinuousLinearMap.comp_apply, e]
    exact A.sub_mem (hgS u hu) (A.smul_mem _ h.2)
  have hle := hmax hmem
  change f (n * g) ≤ f g at hle
  have hfg : f (n * g) = f g - (2 * β Y / β h) * β (chamberA P) := by
    change ψ (adG P.group (n * g) x) = ψ (adG P.group g x) - _
    have e2 : ψ ((h : BSpace P) : P.group.E) = β (chamberA P) := hinner (chamberA P)
    rw [hY]
    erw [ψ.map_sub, ψ.map_smul]
    rw [smul_eq_mul, e2]
  have hr0 : 2 * β Y / β h < 0 := div_neg_of_neg_of_pos (by linarith) hpos
  have : 0 < -(2 * β Y / β h) * β (chamberA P) := mul_pos (by linarith) hβ0
  linarith

/-- A regular element of the Lie algebra of the ambient torus on which every positive root is
nonnegative lies in the chamber of the chamber point. -/
theorem pos_iff_of_dominant {Y : subgroupLie P.group (ambientTorus P)}
    (hreg : ∀ α ∈ adjointRoots P.group (ambientTorus P) ⊤, α Y ≠ 0)
    (hdom : ∀ β ∈ PhiG P, 0 ≤ β Y) (α : TorusWeight P.group (ambientTorus P))
    (hα : α ∈ adjointRoots P.group (ambientTorus P) ⊤) :
    0 < α Y ↔ 0 < α (ambientChamberPoint P) := by
  refine ⟨fun hY => ?_, fun hc => lt_of_le_of_ne (hdom α ((mem_PhiG P α).mpr ⟨hα, hc⟩))
    (hreg α hα).symm⟩
  by_contra hc
  have hc' : α (ambientChamberPoint P) < 0 :=
    lt_of_le_of_ne (not_lt.mp hc) (chamberPoint_regular_ambient P α hα)
  have hn := hdom (-α) ((mem_PhiG P (-α)).mpr ⟨InvolutionData.neg_mem_roots P hα, by
    change 0 < -α (ambientChamberPoint P); linarith⟩)
  change 0 ≤ -α Y at hn
  linarith

end Chamber

end PointTransport

open PointTransport FundamentalList in
/-- **Transport of fundamental data.** Every fundamental datum of `H` for a maximal torus and a
regular element has the same representations as a fundamental datum for the ambient torus and
the ambient chamber point of the trivial presentation of the point by `H`. -/
theorem exists_pointFundamental (H : CompactLie) [SimplyConnectedSpace H.G] {T : Subgroup H.G}
    (hT : IsMaximalTorus T) {u₀ : subgroupLie H T}
    (hreg : ∀ α ∈ adjointRoots H T ⊤, α u₀ ≠ 0) (d : FundamentalData H T u₀) :
    ∃ d₀ : FundamentalData (pointPresentation H).group (ambientTorus (pointPresentation H))
      (ambientChamberPoint (pointPresentation H)), List.ofFn d₀.rep = List.ofFn d.rep := by
  let P := pointPresentation H
  let A := subgroupLie P.group (ambientTorus P)
  -- conjugate `T` onto the ambient torus
  obtain ⟨g₁, hg₁⟩ := hT.exists_map_conj_eq (model H.E) (ambientTorus_isMaximalTorus P)
  obtain ⟨e₁, he₁⟩ := exists_adG_equiv (H := P.group) (S := T) (T := ambientTorus P) g₁
    (fun v hv => adG_mem_subgroupLie (H := P.group) g₁ (fun t ht => by
      rw [← hg₁]; exact ⟨t, ht, rfl⟩) hv)
    (fun v hv => adG_mem_subgroupLie (H := P.group) g₁⁻¹ (fun t ht => by
      rw [← hg₁] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have e : g₁⁻¹ * (g₁ * s * g₁⁻¹) * g₁⁻¹⁻¹ = s := by group
      exact (congrArg (· ∈ T) e).mpr hs) hv)
  obtain ⟨d₁, hd₁⟩ := exists_transport (H := P.group) g₁ e₁ he₁ d
  -- move the image of `u₀` into the chamber of the chamber point
  obtain ⟨g₂, Y, hY, hn, hdom⟩ := exists_dominant_normalizing (P := P) (e₁ u₀)
  have hn' : ∀ v ∈ A, adG P.group g₂⁻¹ v ∈ A := by
    let f : A →ₗ[ℝ] A := (adG P.group g₂).toLinearMap.restrict hn
    have hinj : Function.Injective f := fun a b hab => Subtype.ext (by
      have := congrArg (fun z : A => adG P.group g₂⁻¹ (z : P.group.E)) hab
      simpa [f, adG_inv_adG] using this)
    intro v hv
    obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
    have hav : (a : P.group.E) = adG P.group g₂⁻¹ v := by
      have h := congrArg Subtype.val ha
      change adG P.group g₂ a = v at h
      rw [← h, adG_inv_adG]
    rw [← hav]; exact a.2
  obtain ⟨e₂, he₂⟩ := exists_adG_equiv g₂ hn hn'
  obtain ⟨d₂, hd₂⟩ := exists_transport g₂ e₂ he₂ d₁
  have hYe : e₂ (e₁ u₀) = Y := Subtype.ext ((he₂ _).trans hY)
  have hregY : ∀ α ∈ adjointRoots P.group (ambientTorus P) ⊤, α Y ≠ 0 := by
    intro α hα
    have h1 := root_transport g₂⁻¹ e₂.symm (symm_coe g₂ e₂ he₂) hα
    have h2 := root_transport g₁⁻¹ e₁.symm (symm_coe g₁ e₁ he₁) h1
    have h3 := hreg _ h2
    rw [← hYe]; exact h3
  obtain ⟨d₃, hd₃⟩ := exists_rebase (fun α hα => by
    rw [hYe]; exact pos_iff_of_dominant hregY hdom α hα) d₂
  exact ⟨d₃, hd₃.trans (hd₂.trans hd₁)⟩

end CartanDetection
