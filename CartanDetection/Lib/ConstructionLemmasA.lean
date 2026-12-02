module
public import TauCeti.Geometry.Lie.Exponential.Surjectivity
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import CartanDetection.Lib.TorusProjection
public import CartanDetection.Lib.SpinTransport
public import CartanDetection.Lib.FlagManifold
public import TauCeti.Geometry.Lie.Subgroup.Differential

/-! Leaf lemmas for the construction of the Cartan datum: the centraliser of `Lie(T_K)` is
abelian, an infinitesimal intertwiner of unitary representations of a connected group is a
group intertwiner, and `Lie(T_K)` has a basis of periods of the exponential. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie Module
open scoped Manifold ContDiff
namespace CartanDetection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

section Centralizer
variable {X : SymmetricSpace} (P : Presentation X)

local notation "𝔤" => GroupLieAlgebra (model P.group.E) P.group.G

theorem groupBracket_add_right (u a b : P.group.E) :
    groupBracket P.group u (a + b) = groupBracket P.group u a + groupBracket P.group u b :=
  lie_add (L := 𝔤) (M := 𝔤) u a b

theorem groupBracket_add_left (a b u : P.group.E) :
    groupBracket P.group (a + b) u = groupBracket P.group a u + groupBracket P.group b u :=
  add_lie (L := 𝔤) (M := 𝔤) a b u

theorem groupBracket_zero_right (u : P.group.E) : groupBracket P.group u 0 = 0 :=
  lie_zero (L := 𝔤) (M := 𝔤) u

theorem groupBracket_zero_left (u : P.group.E) : groupBracket P.group 0 u = 0 :=
  zero_lie (L := 𝔤) (M := 𝔤) u

theorem groupBracket_leibniz (x y z : P.group.E) :
    groupBracket P.group x (groupBracket P.group y z) =
      groupBracket P.group (groupBracket P.group x y) z +
        groupBracket P.group y (groupBracket P.group x z) :=
  leibniz_lie (show 𝔤 from x) (show 𝔤 from y) (show 𝔤 from z)

theorem fixed_inter_tangent (z : P.group.E) (h1 : z ∈ sigmaEigenspace P 1)
    (h2 : z ∈ sigmaEigenspace P (-1)) : z = 0 := by
  rw [mem_sigmaEigenspace_one] at h1
  rw [mem_sigmaEigenspace_neg, h1] at h2
  have h : (2 : ℝ) • z = 0 := by
    rw [two_smul]
    nth_rw 2 [h2]
    exact add_neg_cancel z
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- An element centralising `Lie(T_K)` splits into a part in `Lie(T_K)` and a part of `𝔭`
centralising `Lie(T_K)`. -/
theorem torusCentralizer_split (x : P.group.E)
    (hx : ∀ u ∈ torusLie P, groupBracket P.group u x = 0) :
    ∃ a ∈ torusLie P, ∃ b ∈ sigmaEigenspace P (-1), x = a + b ∧
      ∀ u ∈ torusLie P, groupBracket P.group u b = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := fixed_add_tangent P x
  have hb0 (u : P.group.E) (hu : u ∈ torusLie P) : groupBracket P.group u b = 0 := by
    have h := hx u hu
    rw [groupBracket_add_right] at h
    have h1 := bracket_mem_fixed P u a (torusLie_le P hu) ha
    have h2 := bracket_fixed_tangent P u b (torusLie_le P hu) hb
    refine fixed_inter_tangent P _ ?_ h2
    rw [eq_neg_of_add_eq_zero_left h] at h1
    exact (Submodule.neg_mem_iff _).mp h1
  have ha0 (u : P.group.E) (hu : u ∈ torusLie P) : groupBracket P.group u a = 0 := by
    have h := hx u hu
    rw [groupBracket_add_right, hb0 u hu, add_zero] at h
    exact h
  exact ⟨a, torusLie_central P a ha ha0, b, hb, rfl, hb0⟩

/-- The centraliser of `Lie(T_K)` in `𝔤` is abelian. -/
theorem torusCentralizer_abelian (x y : P.group.E)
    (hx : ∀ u ∈ torusLie P, groupBracket P.group u x = 0)
    (hy : ∀ u ∈ torusLie P, groupBracket P.group u y = 0) : groupBracket P.group x y = 0 := by
  obtain ⟨a, ha, b, hb, rfl, hbc⟩ := torusCentralizer_split P x hx
  obtain ⟨c, hc, d, hd, rfl, hdc⟩ := torusCentralizer_split P y hy
  have hw𝔨 := bracket_tangent_tangent P b d hb hd
  have hwc (u : P.group.E) (hu : u ∈ torusLie P) :
      groupBracket P.group u (groupBracket P.group b d) = 0 := by
    rw [groupBracket_leibniz, hbc u hu, hdc u hu, groupBracket_zero_left,
      groupBracket_zero_right, add_zero]
  have hw := torusLie_central P _ hw𝔨 hwc
  have hB : P.B (groupBracket P.group b d) (groupBracket P.group b d) = 0 := by
    rw [metric_bracket P b d (groupBracket P.group b d), groupBracket_skew P d, hdc _ hw,
      neg_zero]
    exact (P.B b).map_zero
  have hw0 : groupBracket P.group b d = 0 := by
    by_contra hne
    exact (P.posB _ hne).ne' hB
  rw [groupBracket_add_left, groupBracket_add_right, groupBracket_add_right,
    torusLie_abelian P a c ha hc, hdc a ha, groupBracket_skew P b c, hbc c hc, hw0, neg_zero,
    add_zero, add_zero]

end Centralizer

section Intertwiner
variable {U : CompactLie}

/-- The derivative of an orbit curve `t ↦ ρ(exp(t u)) w` of a representation. -/
theorem hasDerivAt_act_exp (ρ : UnitaryRep U) (u : U.E) (w : ρ.V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.act (mulInvariantExp (I := model U.E) (G := U.G) (s • u)) w)
      (repD ρ u (ρ.act (mulInvariantExp (I := model U.E) (G := U.G) (t • u)) w)) t := by
  let γ (t : ℝ) : U.G := mulInvariantExp (I := model U.E) (G := U.G) (t • u)
  have hadd (t s : ℝ) : γ (t + s) = γ t * γ s := mulInvariantExp_add_smul u t s
  have hd : HasDerivAt (fun t => ρ.act (γ t)) (repD ρ u) 0 :=
    (ρ.smooth.mdifferentiable (by simp) 1).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero u
  let ev : (ρ.V →L[ℂ] ρ.V) →L[ℝ] ρ.V :=
    (ContinuousLinearMap.apply ℂ ρ.V (ρ.act (γ t) w) :
      (ρ.V →L[ℂ] ρ.V) →L[ℂ] ρ.V).restrictScalars ℝ
  have h0 : HasDerivAt (fun s => ρ.act (γ s) (ρ.act (γ t) w)) (repD ρ u (ρ.act (γ t) w)) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hd
  have h1 : HasDerivAt (fun x : ℝ => ρ.act (γ (x + -t)) (ρ.act (γ t) w))
      (repD ρ u (ρ.act (γ t) w)) t :=
    HasDerivAt.comp_add_const t (-t) (by rw [add_neg_cancel]; exact h0)
  have he : (fun x : ℝ => ρ.act (γ (x + -t)) (ρ.act (γ t) w)) = fun s => ρ.act (γ s) w := by
    funext x
    change (ρ.act (γ (x + -t)) * ρ.act (γ t)) w = ρ.act (γ x) w
    rw [← map_mul, ← hadd]
    congr 3
    ring
  rw [he] at h1
  exact h1

/-- An infinitesimal intertwiner intertwines the actions of exponentials. -/
theorem intertwiner_exp (ρ ρ' : UnitaryRep U) (e : ρ.V ≃L[ℂ] ρ'.V)
    (h : ∀ x v, e (repD ρ x v) = repD ρ' x (e v)) (u : U.E) (v : ρ.V) :
    e (ρ.act (mulInvariantExp (I := model U.E) (G := U.G) u) v) =
      ρ'.act (mulInvariantExp (I := model U.E) (G := U.G) u) (e v) := by
  let γ (t : ℝ) : U.G := mulInvariantExp (I := model U.E) (G := U.G) (t • u)
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  let eR : ρ.V →L[ℝ] ρ'.V := (e : ρ.V →L[ℂ] ρ'.V).restrictScalars ℝ
  let D : ρ'.V →L[ℝ] ρ'.V := (repD ρ' u).restrictScalars ℝ
  let a (t : ℝ) : ρ'.V := e (ρ.act (γ t) v)
  let b (t : ℝ) : ρ'.V := ρ'.act (γ t) (e v)
  have ha (t : ℝ) : HasDerivAt a (D (a t)) t := by
    have h1 : HasDerivAt (fun s => eR (ρ.act (γ s) v)) (eR (repD ρ u (ρ.act (γ t) v))) t :=
      eR.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_act_exp ρ u v t)
    have h2 : eR (repD ρ u (ρ.act (γ t) v)) = D (a t) := h u _
    rw [h2] at h1
    exact h1
  have hb (t : ℝ) : HasDerivAt b (D (b t)) t := hasDerivAt_act_exp ρ' u (e v) t
  have hab : a = b :=
    ODE_solution_unique_univ (v := fun _ => D) (s := fun _ => Set.univ) (K := ‖D‖₊) (t₀ := 0)
      (fun _ => D.lipschitzWith.lipschitzOnWith) (fun t => ⟨ha t, Set.mem_univ _⟩)
      (fun t => ⟨hb t, Set.mem_univ _⟩) (by
        change e (ρ.act (γ 0) v) = ρ'.act (γ 0) (e v)
        rw [hγ0, map_one, map_one]
        rfl)
  have h1 := congrFun hab 1
  change e (ρ.act (mulInvariantExp (I := model U.E) (G := U.G) ((1 : ℝ) • u)) v) =
    ρ'.act (mulInvariantExp (I := model U.E) (G := U.G) ((1 : ℝ) • u)) (e v) at h1
  rw [one_smul] at h1
  exact h1

/-- On a connected group, an infinitesimal intertwiner of unitary representations is a
group intertwiner. -/
theorem intertwiner_of_differential [ConnectedSpace U.G] (ρ ρ' : UnitaryRep U)
    (e : ρ.V ≃L[ℂ] ρ'.V) (h : ∀ x v, e (repD ρ x v) = repD ρ' x (e v)) :
    ∀ g v, e (ρ.act g v) = ρ'.act g (e v) := by
  intro g v
  obtain ⟨Y, rfl⟩ := lieExp_surjective_of_compact_connected (I := model U.E) (G := U.G) g
  have hY := lieExp_coords U Y 1
  rw [one_smul, one_smul] at hY
  rw [hY]
  exact intertwiner_exp ρ ρ' e h _ v

end Intertwiner

section Periods
variable {X : SymmetricSpace} (P : Presentation X)

/-- `Lie(T_K)` has a basis consisting of periods of the exponential. -/
theorem exists_period_basis :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (torusLie P))) ℝ (torusLie P),
      ∀ l, mulInvariantExp (I := model P.group.E) (G := P.group.G)
        ((b l : torusLie P) : P.group.E) = 1 := by
  have hT := isotropyTorus_isTorus P
  have hcl := FlagManifold.closedTorus P
  refine hT.elim (I := model P.group.E) fun d => ?_
  intros
  let := d.chartedSpace
  let := d.lieGroup
  let F := (lieSubalgebraOfSubgroup (I := model P.group.E) (isotropyTorus P)).toSubmodule
  let LT := LeftInvariantDerivation (model F) (TK P)
  let φ : LT →ₗ[ℝ] P.group.E :=
    (lieCoords P.group).toLinearEquiv.toLinearMap ∘ₗ (d.lieMapSubtypeVal : LT →ₗ[ℝ] _)
  have hφmem (Y : LT) : φ Y ∈ torusLie P :=
    lieCoords_mem_subgroupLie P.group _ hcl _ (d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y)
  let ψ : LT →ₗ[ℝ] torusLie P := φ.codRestrict (torusLie P) hφmem
  have hinj : Function.Injective ψ := fun Y Z hYZ =>
    d.injective_lieMapSubtypeVal ((lieCoords P.group).injective (congrArg Subtype.val hYZ))
  have hsurj : Function.Surjective ψ := by
    rintro ⟨v, hv⟩
    obtain ⟨Z, hZ, rfl⟩ := exists_lieCoords_of_mem_subgroupLie P.group _ hcl v hv
    rw [← d.range_lieMapSubtypeVal_eq] at hZ
    obtain ⟨Y, rfl⟩ := hZ
    exact ⟨Y, rfl⟩
  let Ψ : LT ≃ₗ[ℝ] torusLie P := LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  let S : Set LT := ((lieExpAddMonoidHom (I := model F) (G := TK P)).ker : Set LT)
  have : FiniteDimensional ℝ LT := finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := model F) (n := ∞) (by simp) (1 : TK P))
  have hS : Submodule.span ℝ S = ⊤ := span_ker_lieExpAddMonoidHom_eq_top
  obtain ⟨f, hfS, hfspan, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let b₀ : Module.Basis (Fin (Module.finrank ℝ (Submodule.span ℝ S))) ℝ LT :=
    Module.Basis.mk hfli (by rw [hfspan, hS])
  let b₁ := b₀.map Ψ
  have hn : Module.finrank ℝ (Submodule.span ℝ S) = Module.finrank ℝ (torusLie P) := by
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin]
  refine ⟨b₁.reindex (finCongr hn), fun l => ?_⟩
  rw [Module.Basis.reindex_apply]
  change mulInvariantExp (I := model P.group.E) (G := P.group.G)
    ((Ψ (b₀ ((finCongr hn).symm l)) : torusLie P) : P.group.E) = 1
  rw [Module.Basis.mk_apply]
  have h1 : lieExp (f ((finCongr hn).symm l)) = 1 :=
    mem_ker_lieExpAddMonoidHom.mp (hfS _)
  have h2 : d.subtypeVal (lieExp (f ((finCongr hn).symm l))) =
      lieExp (lieMap d.subtypeVal (f ((finCongr hn).symm l))) := map_lieExp d.subtypeVal _
  have h4 : d.subtypeVal (lieExp (f ((finCongr hn).symm l))) = 1 :=
    (congrArg d.subtypeVal h1).trans (map_one d.subtypeVal)
  have h3 := lieExp_coords P.group (d.lieMapSubtypeVal (f ((finCongr hn).symm l))) 1
  rw [one_smul, one_smul] at h3
  change mulInvariantExp (I := model P.group.E) (G := P.group.G)
    (lieCoords P.group (d.lieMapSubtypeVal (f ((finCongr hn).symm l))) : P.group.E) = 1
  have h5 : d.lieMapSubtypeVal (f ((finCongr hn).symm l)) =
      lieMap d.subtypeVal (f ((finCongr hn).symm l)) := d.lieMapSubtypeVal_apply _
  rw [h5] at h3
  rw [h5]
  exact h3.symm.trans (h2.symm.trans h4)

end Periods

end CartanDetection
