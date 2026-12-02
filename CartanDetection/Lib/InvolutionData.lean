module
public import CartanDetection.Lib.FundamentalList
public import CartanDetection.Lib.Construction
public import CartanDetection.Lib.SymmetricCurvature
public import CartanDetection.Lib.RepDifferential
public import TauCeti.Algebra.Lie.HighestWeight.Irreducible
public import Mathlib.Algebra.Lie.OfAssociative

/-! The involution data of the construction: the permutation of the fundamental representations
induced by `σ`, the choice of orbit complement, the orbit count, and the intertwiners
`ρ_{τ(i)} ≅ ρ_i ∘ σ`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie LieAlgebra Module TensorProduct
open scoped Manifold ContDiff TensorProduct
namespace CartanDetection
namespace InvolutionData
open FundamentalList ToralCartan UnitaryIntegration LieModule

attribute [local instance] ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Orbit combinatorics of an involution of `Fin n` -/
section Abstract
variable {n : ℕ} (τ : Equiv.Perm (Fin n))

/-- The indices moved downwards by `τ`. -/
def lower : Finset (Fin n) := Finset.univ.filter fun i => τ i < i

/-- The increasing enumeration of the indices moved downwards. -/
def complement : Fin (lower τ).card ↪ Fin n := ((lower τ).orderEmbOfFin rfl).toEmbedding

theorem range_complement : Set.range (complement τ) = {i | τ i < i} := by
  ext i
  have h := Finset.range_orderEmbOfFin (lower τ) rfl
  change i ∈ Set.range ((lower τ).orderEmbOfFin rfl) ↔ _
  rw [h]
  simp [lower]

theorem mem_complement (hτ : Function.Involutive τ) (i : Fin n) :
    i ∈ Set.range (complement τ) ↔ τ i ∉ Set.range (complement τ) ∧ τ i ≠ i := by
  rw [range_complement]
  simp only [Set.mem_ofPred_eq, hτ i, not_lt]
  constructor
  · intro h
    exact ⟨h.le, h.ne⟩
  · rintro ⟨h1, h2⟩
    exact lt_of_le_of_ne h1 h2

theorem length_representativeIndices :
    (representativeIndices (complement τ)).length = Fintype.card {i : Fin n // ¬ τ i < i} := by
  classical
  unfold representativeIndices
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), Fintype.card_subtype]
  congr 1
  ext i
  simp [range_complement]

end Abstract

/-! ### The involution on the Lie algebra of the ambient torus -/
section Torus
variable {X : SymmetricSpace} (P : Presentation X)

local notation "TA" => subgroupLie P.group (ambientTorus P)
local notation "𝔤" => GroupLieAlgebra (model P.group.E) P.group.G
local notation "u₀" => ambientChamberPoint P

instance simplyConnectedGroup : SimplyConnectedSpace P.group.G := P.simplyConnected

instance ambientFact : Fact (IsMaximalTorus (ambientTorus P)) := ⟨ambientTorus_isMaximalTorus P⟩

/-- The differential of the involution on the Lie algebra of the ambient torus. -/
def sigmaT : TA ≃ₗ[ℝ] TA :=
  LinearEquiv.ofInvolutive
    { toFun := fun x => ⟨dsigma P x.val, by
        exact (subgroupLie_ambientTorus P).ge (dsigma_mem_torusCentralizer P x.val
          ((subgroupLie_ambientTorus P).le x.prop))⟩
      map_add' := fun x y => Subtype.ext (map_add (dsigma P) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (dsigma P) c x.val) }
    (fun x => Subtype.ext (dsigma_dsigma P x.val))

theorem sigmaT_coe (x : TA) : (sigmaT P x : P.group.E) = dsigma P x.val := rfl

theorem sigmaT_sigmaT (x : TA) : sigmaT P (sigmaT P x) = x :=
  Subtype.ext (dsigma_dsigma P x.val)

theorem sigmaT_of_mem (x : TA) (hx : x.val ∈ torusLie P) : sigmaT P x = x :=
  Subtype.ext ((mem_sigmaEigenspace_one P x.val).mp (torusLie_le P hx))

theorem sigmaT_chamber : sigmaT P u₀ = u₀ := sigmaT_of_mem P _ (chamberPoint P).prop

/-- Precomposition of a torus weight with the involution. -/
def twist (α : TorusWeight P.group (ambientTorus P)) : TorusWeight P.group (ambientTorus P) :=
  α ∘ₗ (sigmaT P).toLinearMap

theorem twist_apply (α : TorusWeight P.group (ambientTorus P)) (u : TA) :
    twist P α u = α (sigmaT P u) := rfl

theorem twist_twist (α : TorusWeight P.group (ambientTorus P)) : twist P (twist P α) = α := by
  ext u
  rw [twist_apply, twist_apply, sigmaT_sigmaT]

theorem twist_add (α β : TorusWeight P.group (ambientTorus P)) :
    twist P (α + β) = twist P α + twist P β := rfl

theorem rotation_twist {α : TorusWeight P.group (ambientTorus P)} {x y : P.group.E}
    (h : IsRotationPair α x y) : IsRotationPair (twist P α) (dsigma P x) (dsigma P y) := by
  intro u
  have key (z : P.group.E) : groupBracket P.group u (dsigma P z) =
      dsigma P (groupBracket P.group (sigmaT P u) z) := by
    rw [dsigma_bracket, sigmaT_coe, dsigma_dsigma]
  refine ⟨?_, ?_⟩
  · rw [key, (h (sigmaT P u)).1, map_smul]; rfl
  · rw [key, (h (sigmaT P u)).2, map_smul]; rfl

theorem twist_mem_roots {α : TorusWeight P.group (ambientTorus P)}
    (hα : α ∈ adjointRoots P.group (ambientTorus P) ⊤) :
    twist P α ∈ adjointRoots P.group (ambientTorus P) ⊤ := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := hα
  refine ⟨fun h0 => hne ?_, dsigma P x, trivial, dsigma P y, trivial, fun h0 => hx ?_,
    rotation_twist P hxy⟩
  · rw [← twist_twist P α, h0]; rfl
  · rw [← dsigma_dsigma P x, h0, map_zero]

theorem twist_mem_positive {α : TorusWeight P.group (ambientTorus P)}
    (hα : α ∈ positiveReal P.group (ambientTorus P) u₀) :
    twist P α ∈ positiveReal P.group (ambientTorus P) u₀ :=
  ⟨twist_mem_roots P hα.1, by rw [twist_apply, sigmaT_chamber]; exact hα.2⟩

theorem twist_mem_simple {α : TorusWeight P.group (ambientTorus P)}
    (hα : α ∈ simpleReal P.group (ambientTorus P) u₀) :
    twist P α ∈ simpleReal P.group (ambientTorus P) u₀ := by
  refine ⟨twist_mem_positive P hα.1, ?_⟩
  rintro ⟨β, hβ, γ, hγ, he⟩
  exact hα.2 ⟨twist P β, twist_mem_positive P hβ, twist P γ, twist_mem_positive P hγ, by
    rw [← twist_twist P α, he, twist_add]⟩

/-- The presentation metric on the model space. -/
def metricE : P.group.E →ₗ[ℝ] P.group.E →ₗ[ℝ] ℝ := P.B

theorem metricE_bracket (x y z : P.group.E) :
    metricE P (groupBracket P.group x y) z = metricE P x (groupBracket P.group y z) :=
  metric_bracket P x y z

theorem metricE_pos (v : P.group.E) (hv : v ≠ 0) : 0 < metricE P v v := P.posB v hv

/-- The linear form `B(h, ·)` of a coroot is proportional to the root. -/
theorem isCoroot_form {α : TorusWeight P.group (ambientTorus P)} {h : TA} (hh : IsCoroot α h) :
    ∃ k : ℝ, ∀ u : TA, metricE P (h : P.group.E) (u : P.group.E) = k * α u := by
  obtain ⟨-, x, y, hxy, c, hc⟩ := hh
  refine ⟨c * metricE P x x, fun u => ?_⟩
  have h1 : groupBracket P.group y u = α u • x := by
    rw [groupBracket_skew, (hxy u).2, neg_smul, neg_neg]
  rw [hc, map_smul, LinearMap.smul_apply, metricE_bracket, h1, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The oriented coroot of a real root is unique. -/
theorem isCoroot_unique {α : TorusWeight P.group (ambientTorus P)} {h h' : TA}
    (hh : IsCoroot α h) (hh' : IsCoroot α h') : h = h' := by
  obtain ⟨k, hk⟩ := isCoroot_form P hh
  obtain ⟨k', hk'⟩ := isCoroot_form P hh'
  have hz (w : TA) (hw : ∀ u : TA, metricE P (w : P.group.E) (u : P.group.E) = 0) : w = 0 := by
    by_contra hne
    exact (metricE_pos P (w : P.group.E) (fun h0 => hne (Subtype.ext h0))).ne' (hw w)
  have h1 : k' • h - k • h' = 0 := hz _ fun u => by
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, hk, hk', smul_eq_mul]
    ring
  have h2 := congrArg α h1
  rw [map_sub, map_smul, map_smul, hh.1, hh'.1, map_zero, smul_eq_mul, smul_eq_mul] at h2
  have hkk : k' = k := by linarith
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : h = 0 := hz h fun u => by rw [hk]; ring
    have h3 := hh.1
    rw [h0, map_zero] at h3
    norm_num at h3
  rw [hkk, ← smul_sub] at h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hk0)

theorem isCoroot_twist {α : TorusWeight P.group (ambientTorus P)} {h : TA} (hh : IsCoroot α h) :
    IsCoroot (twist P α) (sigmaT P h) := by
  obtain ⟨h2, x, y, hxy, c, hc⟩ := hh
  refine ⟨by rw [twist_apply, sigmaT_sigmaT]; exact h2, dsigma P x, dsigma P y,
    rotation_twist P hxy, c, ?_⟩
  rw [sigmaT_coe, hc, map_smul, dsigma_bracket]

theorem neg_mem_roots {α : TorusWeight P.group (ambientTorus P)}
    (hα : α ∈ adjointRoots P.group (ambientTorus P) ⊤) :
    -α ∈ adjointRoots P.group (ambientTorus P) ⊤ := by
  obtain ⟨hne, x, -, y, -, hx, hxy⟩ := hα
  exact ⟨neg_ne_zero.mpr hne, -x, trivial, y, trivial, neg_ne_zero.mpr hx, rotation_conj hxy⟩

/-- The roots separate the points of the Lie algebra of the torus (semisimplicity). -/
theorem eq_zero_of_roots (u : TA)
    (h : ∀ α ∈ adjointRoots P.group (ambientTorus P) ⊤, α u = 0) : u = 0 := by
  have h1 : tR P.group (ambientTorus P) u = 0 := by
    have hs := RootPairing.IsRootSystem.span_root_eq_top (P := IsKilling.rootSystem
      (complexSub (realTorus P.group (ambientTorus P))))
    have hle : Submodule.span ℂ (Set.range (IsKilling.rootSystem
        (complexSub (realTorus P.group (ambientTorus P)))).root) ≤
        LinearMap.ker (Module.Dual.eval ℂ _ (tR P.group (ambientTorus P) u)) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply,
          realRoot_spec P.group (ambientTorus P) i u,
          h _ (realRoot_mem P.group (ambientTorus P) i)]
        simp)
    rw [hs] at hle
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => hle (Submodule.mem_top (x := f))
  apply (Module.forall_dual_apply_eq_zero_iff ℝ u).mp
  intro α
  obtain ⟨χ, hχ⟩ := exists_complexifies P.group (ambientTorus P) α
  have h2 := hχ u
  rw [h1, map_zero] at h2
  simpa using h2.symm

variable (d : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P))

theorem exists_swap (j : Fin d.rank) : ∃ k, d.root k = twist P (d.root j) :=
  d.root_surjective _ (twist_mem_simple P (d.root_mem j))

def swapFun (j : Fin d.rank) : Fin d.rank := (exists_swap P d j).choose

theorem root_swapFun (j : Fin d.rank) : d.root (swapFun P d j) = twist P (d.root j) :=
  (exists_swap P d j).choose_spec

theorem swapFun_involutive : Function.Involutive (swapFun P d) := fun j =>
  d.root_injective (by rw [root_swapFun, root_swapFun, twist_twist])

/-- The involution of the simple roots induced by `σ`. -/
def swap : Equiv.Perm (Fin d.rank) := (swapFun_involutive P d).toPerm

theorem swap_involutive : Function.Involutive (swap P d) := swapFun_involutive P d

theorem root_swap (j : Fin d.rank) : d.root (swap P d j) = twist P (d.root j) :=
  root_swapFun P d j

theorem coroot_swap (j : Fin d.rank) : d.coroot (swap P d j) = sigmaT P (d.coroot j) :=
  isCoroot_unique P (d.isCoroot _) (by rw [root_swap]; exact isCoroot_twist P (d.isCoroot j))

theorem positive_vanish (u : TA) (h : ∀ j, d.root j u = 0) :
    ∀ α ∈ positiveReal P.group (ambientTorus P) u₀, α u = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α₀, hα₀, hα₀u⟩ := hcon
  let S : Set (TorusWeight P.group (ambientTorus P)) :=
    {α | α ∈ positiveReal P.group (ambientTorus P) u₀ ∧ α u ≠ 0}
  have hfin : S.Finite :=
    (adjointRoots_finite P.group (ambientTorus P) ⊤).subset fun α hα => hα.1.1
  obtain ⟨α, hα, hmin⟩ := Set.exists_min_image S (fun α => α u₀) hfin ⟨α₀, hα₀, hα₀u⟩
  have hns : α ∉ simpleReal P.group (ambientTorus P) u₀ := fun hs => by
    obtain ⟨j, hj⟩ := d.root_surjective α hs
    exact hα.2 (hj ▸ h j)
  have hdec : ∃ β ∈ positiveReal P.group (ambientTorus P) u₀,
      ∃ γ ∈ positiveReal P.group (ambientTorus P) u₀, α = β + γ := by
    by_contra hno
    exact hns ⟨hα.1, hno⟩
  obtain ⟨β, hβ, γ, hγ, he⟩ := hdec
  have hsum : α u₀ = β u₀ + γ u₀ := by rw [he]; rfl
  have hu : β u + γ u ≠ 0 := by
    have := hα.2
    rwa [he] at this
  by_cases hb : β u = 0
  · have hg : γ u ≠ 0 := fun h0 => hu (by rw [hb, h0, add_zero])
    have := hmin γ ⟨hγ, hg⟩
    have := hβ.2
    linarith
  · have := hmin β ⟨hβ, hb⟩
    have := hγ.2
    linarith

theorem root_ker (u : TA) (h : ∀ j, d.root j u = 0) : u = 0 := by
  apply eq_zero_of_roots P
  intro α hα
  rcases lt_or_gt_of_ne (chamberPoint_regular_ambient P α hα) with hneg | hpos
  · have := positive_vanish P d u h (-α) ⟨neg_mem_roots P hα, by
      rw [LinearMap.neg_apply]; linarith⟩
    simpa using this
  · exact positive_vanish P d u h α ⟨hα, hpos⟩

theorem finrank_le_rank : Module.finrank ℝ TA ≤ d.rank := by
  let f : TA →ₗ[ℝ] (Fin d.rank → ℝ) := LinearMap.pi fun j => d.root j
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun u hu =>
    root_ker P d u fun j => congrFun hu j
  simpa using LinearMap.finrank_le_finrank_of_injective hf

theorem coroot_linearIndependent : LinearIndependent ℝ d.coroot := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (d.weight i) hg
  simpa [map_sum, d.weight_coroot] using this

/-- The simple coroots span the Lie algebra of the ambient torus. -/
theorem coroot_span : Submodule.span ℝ (Set.range d.coroot) = ⊤ :=
  (coroot_linearIndependent P d).span_eq_top_of_card_eq_finrank'
    (le_antisymm (coroot_linearIndependent P d).fintype_card_le_finrank
      (by simpa using finrank_le_rank P d))

theorem rank_eq : d.rank = Module.finrank ℝ TA :=
  le_antisymm (by simpa using (coroot_linearIndependent P d).fintype_card_le_finrank)
    (finrank_le_rank P d)

theorem weight_swap (i : Fin d.rank) : d.weight (swap P d i) = twist P (d.weight i) := by
  classical
  apply LinearMap.ext_on_range (coroot_span P d)
  intro j
  rw [twist_apply, ← coroot_swap, d.weight_coroot, d.weight_coroot]
  have hinv := swap_involutive P d
  by_cases h : swap P d i = j
  · rw [ite_eq_left h, ite_eq_left (by rw [← h, hinv i])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', hinv j]))]

theorem eq_zero_of_weights (y : TA) (h : ∀ i, d.weight i y = 0) : y = 0 := by
  classical
  have hy : y ∈ Submodule.span ℝ (Set.range d.coroot) := by
    rw [coroot_span]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  have hc : ∀ i, c i = 0 := fun i => by simpa [map_sum, d.weight_coroot] using h i
  simp [hc]

/-- The number of orbits of the involution on the simple roots is the rank of `K`. -/
theorem finrank_torusLie :
    Module.finrank ℝ (torusLie P) = Fintype.card {i : Fin d.rank // ¬ swap P d i < i} := by
  classical
  have hinv := swap_involutive P d
  let incl : torusLie P →ₗ[ℝ] TA := Submodule.inclusion (torusLie_le_ambient P)
  let Ψ : torusLie P →ₗ[ℝ] ({i : Fin d.rank // ¬ swap P d i < i} → ℝ) :=
    LinearMap.pi fun i => d.weight i.val ∘ₗ incl
  have hfix (x : torusLie P) : sigmaT P (incl x) = incl x := sigmaT_of_mem P _ x.prop
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).mpr fun x hx => ?_
    have hw : ∀ i, d.weight i (incl x) = 0 := by
      intro i
      by_cases hi : swap P d i < i
      · have hi' : ¬ swap P d (swap P d i) < swap P d i := by rw [hinv i]; exact hi.not_gt
        have h1 : d.weight (swap P d i) (incl x) = 0 := congrFun hx ⟨swap P d i, hi'⟩
        have h2 := weight_swap P d (swap P d i)
        rw [hinv i] at h2
        rw [h2, twist_apply, hfix]
        exact h1
      · exact congrFun hx ⟨i, hi⟩
    have h0 := eq_zero_of_weights P d _ hw
    have h3 : ((incl x : TA) : P.group.E) = 0 := congrArg Subtype.val h0
    exact Subtype.ext h3
  have hsurj : Function.Surjective Ψ := by
    intro a
    let a' : Fin d.rank → ℝ := fun i =>
      if h : swap P d i < i then a ⟨swap P d i, by rw [hinv i]; exact h.not_gt⟩ else a ⟨i, h⟩
    have ha' (i : Fin d.rank) : a' (swap P d i) = a' i := by
      rcases lt_trichotomy (swap P d i) i with hlt | heq | hgt
      · have h1 : ¬ swap P d (swap P d i) < swap P d i := by rw [hinv i]; exact hlt.not_gt
        simp only [a']
        rw [dite_eq_right h1, dite_eq_left hlt]
      · rw [heq]
      · have h1 : swap P d (swap P d i) < swap P d i := by rw [hinv i]; exact hgt
        simp only [a']
        rw [dite_eq_left h1, dite_eq_right hgt.not_gt]
        congr 1
        exact Subtype.ext (hinv i)
    let y : TA := ∑ i, a' i • d.coroot i
    have hy : sigmaT P y = y := by
      simp only [y, map_sum, map_smul, ← coroot_swap]
      rw [← Equiv.sum_comp (swap P d) fun i => a' i • d.coroot i]
      exact Finset.sum_congr rfl fun i _ => by rw [ha']
    have hmem : y.val ∈ torusLie P := by
      apply torusLie_central P
      · rw [mem_sigmaEigenspace_one, ← sigmaT_coe, hy]
      · exact (mem_subgroupLie_ambientTorus P y.val).mp y.prop
    refine ⟨⟨y.val, hmem⟩, funext fun i => ?_⟩
    change d.weight i.val y = a i
    simp only [y, map_sum, map_smul, d.weight_coroot, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, a']
    rw [dite_eq_right i.prop]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩),
    Module.finrank_fintype_fun_eq_card]

end Torus

/-! ### Unitary representations as modules over the complexified Lie algebra -/
section RepModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {U : CompactLie}

local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] LeftInvariantDerivation (model U.E) U.G

theorem repD_bracket (ρ : UnitaryRep U) (x y : U.E) :
    repD ρ (groupBracket U x y) = repD ρ x * repD ρ y - repD ρ y * repD ρ x :=
  homDifferential_bracket U ρ.act ρ.smooth x y

/-- The differential of a unitary representation as a real Lie algebra homomorphism. -/
def diffHom (ρ : UnitaryRep U) : 𝔲 →ₗ⁅ℝ⁆ Module.End ℂ ρ.V where
  toFun x := (repD ρ (velocity U x)).toLinearMap
  map_add' x y := by
    rw [map_add, map_add]; rfl
  map_smul' c x := by
    rw [map_smul, map_smul]; rfl
  map_lie' {x y} := by
    have h : velocity U ⁅x, y⁆ = groupBracket U (velocity U x) (velocity U y) :=
      (lieCoords U).map_lie x y
    rw [h, repD_bracket]
    rfl

theorem diffHom_apply (ρ : UnitaryRep U) (x : 𝔲) (v : ρ.V) :
    diffHom ρ x v = repD ρ (lieCoords U x : U.E) v := rfl

/-- The carrier of a unitary representation, as a module over the complexified Lie algebra. -/
def RepMod (ρ : UnitaryRep U) : Type := ρ.V

instance (ρ : UnitaryRep U) : AddCommGroup (RepMod ρ) := inferInstanceAs (AddCommGroup ρ.V)
instance (ρ : UnitaryRep U) : Module ℂ (RepMod ρ) := inferInstanceAs (Module ℂ ρ.V)
instance (ρ : UnitaryRep U) : LieRingModule LC (RepMod ρ) :=
  LieRingModule.compLieHom ρ.V (LieHom.liftBaseChange ℂ (diffHom ρ))
instance (ρ : UnitaryRep U) : LieModule ℂ LC (RepMod ρ) :=
  LieModule.compLieHom ρ.V (LieHom.liftBaseChange ℂ (diffHom ρ))

/-- A vector of the representation, as an element of the Lie module. -/
def toMod (ρ : UnitaryRep U) (v : ρ.V) : RepMod ρ := v

theorem lie_one_tmul (ρ : UnitaryRep U) (x : 𝔲) (v : RepMod ρ) :
    ⁅((1 : ℂ) ⊗ₜ[ℝ] x : LC), v⁆ = repD ρ (lieCoords U x : U.E) (v : ρ.V) := by
  change (LieHom.liftBaseChange ℂ (diffHom ρ) ((1 : ℂ) ⊗ₜ[ℝ] x)) (v : ρ.V) = _
  rw [LieHom.liftBaseChange_tmul, one_smul]
  rfl

end RepModule

/-! ### Irreducibility and highest weight vectors of unitary representations -/
section Highest
variable (U : CompactLie) [SimplyConnectedSpace U.G]

local notation "𝔲" => LeftInvariantDerivation (model U.E) U.G
local notation "LC" => ℂ ⊗[ℝ] LeftInvariantDerivation (model U.E) U.G

/-- A complex subspace stable under the differential is stable under the group. -/
theorem act_mem_of_stable (ρ : UnitaryRep U) (W : Submodule ℂ ρ.V)
    (hW : ∀ x : U.E, ∀ w ∈ W, repD ρ x w ∈ W) (g : U.G) (w : ρ.V) (hw : w ∈ W) :
    ρ.act g w ∈ W := by
  obtain ⟨Y, rfl⟩ := lieExp_surjective_of_compact_connected (I := model U.E) (G := U.G) g
  have hY := lieExp_coords U Y 1
  rw [one_smul, one_smul] at hY
  rw [hY]
  generalize (lieCoords U Y : U.E) = u
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let fC : ρ.V →L[ℂ] ρ.V := (C.projection W hC.symm).toContinuousLinearMap
  have hker (z : ρ.V) : fC z = 0 ↔ z ∈ W := Submodule.projection_apply_eq_zero_iff hC.symm
  have hsub (z : ρ.V) : z - fC z ∈ W := Submodule.sub_projection_mem hC.symm z
  let γ (t : ℝ) : U.G := mulInvariantExp (I := model U.E) (G := U.G) (t • u)
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul]; exact mulInvariantExp_zero
  let fR : ρ.V →L[ℝ] ρ.V := fC.restrictScalars ℝ
  let F : ρ.V →L[ℝ] ρ.V := (fC ∘L repD ρ u).restrictScalars ℝ
  let b (t : ℝ) : ρ.V := fC (ρ.act (γ t) w)
  have hb (t : ℝ) : HasDerivAt b (F (b t)) t := by
    have h1 : HasDerivAt (fun s => fR (ρ.act (γ s) w)) (fR (repD ρ u (ρ.act (γ t) w))) t :=
      fR.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_act_exp ρ u w t)
    have h2 : fR (repD ρ u (ρ.act (γ t) w)) = F (b t) := by
      have h3 := (hker _).mpr (hW u _ (hsub (ρ.act (γ t) w)))
      rw [map_sub, map_sub, sub_eq_zero] at h3
      exact h3
    rw [h2] at h1
    exact h1
  have h0 (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ρ.V)) (F 0) t := by
    rw [map_zero]; exact hasDerivAt_const t (0 : ρ.V)
  have hb0 : b = fun _ => 0 :=
    ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => Set.univ) (K := ‖F‖₊) (t₀ := 0)
      (fun _ => F.lipschitzWith.lipschitzOnWith) (fun t => ⟨hb t, Set.mem_univ _⟩)
      (fun t => ⟨h0 t, Set.mem_univ _⟩) (by
        change fC (ρ.act (γ 0) w) = 0
        rw [hγ0, map_one]
        exact (hker w).mpr hw)
  have h1 := congrFun hb0 1
  change fC (ρ.act (mulInvariantExp (I := model U.E) (G := U.G) ((1 : ℝ) • u)) w) = 0 at h1
  rw [one_smul] at h1
  exact (hker _).mp h1

/-- An irreducible unitary representation is an irreducible module over the complexified Lie
algebra. -/
theorem isIrreducible_repMod (ρ : UnitaryRep U) (hirr : GroupIrreducible U ρ)
    (hnt : Nontrivial ρ.V) : LieModule.IsIrreducible ℂ LC (RepMod ρ) := by
  have : Nontrivial (RepMod ρ) := hnt
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let W : Submodule ℂ ρ.V := N.toSubmodule
  have hW : ∀ x : U.E, ∀ w ∈ W, repD ρ x w ∈ W := by
    intro x w hw
    obtain ⟨y, rfl⟩ := (velocity U).surjective x
    have h1 : ⁅((1 : ℂ) ⊗ₜ[ℝ] y : LC), toMod ρ w⁆ ∈ N := N.lie_mem hw
    rw [lie_one_tmul] at h1
    exact h1
  rcases hirr W (act_mem_of_stable U ρ W hW) with h | h
  · exact absurd ((LieSubmodule.toSubmodule_eq_bot N).mp h) hN
  · exact (LieSubmodule.toSubmodule_eq_top N).mp h

variable (T : Subgroup U.G) [hT : Fact (IsMaximalTorus T)]

local notation "HR" => realTorus U T
local notation "HC" => complexSub (realTorus U T)
local notation "PC" => IsKilling.rootSystem (complexSub (realTorus U T))

omit [SimplyConnectedSpace U.G] hT in
/-- The Cartan subalgebra acts by `χ` on a vector on which the real torus does. -/
theorem cartan_action {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule LC M]
    [LieModule ℂ LC M] (χ : Dual ℂ HC) (m : M)
    (h : ∀ x : HR, ⁅((1 : ℂ) ⊗ₜ[ℝ] x.val : LC), m⁆ = χ (torusReal HR x) • m) (z : HC) :
    ⁅(z : LC), m⁆ = χ z • m := by
  obtain ⟨hr, hi⟩ := (mem_complexSub HR z.val).mp z.prop
  let a : HR := ⟨_, hr⟩
  let b : HR := ⟨_, hi⟩
  have he : torusReal HR a + Complex.I • torusReal HR b = z := by
    apply Subtype.ext
    change 1 ⊗ₜ[ℝ] a.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b.val) = z.val
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact one_tmul_realPart_add_I_tmul_imaginaryPart _ z.val
  have hz : (z : LC) = (1 : ℂ) ⊗ₜ[ℝ] a.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] b.val) := by
    rw [← he]; rfl
  rw [hz, add_lie, smul_lie, h, h, ← he, map_add, map_smul, add_smul, smul_eq_mul, mul_smul]

theorem real_action (ρ : UnitaryRep U) (m : ρ.V) (χ : Dual ℂ HC) (ν : TorusWeight U T)
    (hχ : Complexifies U T χ ν)
    (h : ∀ u : subgroupLie U T, repD ρ u.val m = (Complex.I * (ν u : ℂ)) • m) (x : HR) :
    ⁅((1 : ℂ) ⊗ₜ[ℝ] x.val : LC), toMod ρ m⁆ = χ (torusReal HR x) • toMod ρ m := by
  rw [lie_one_tmul, hχ.real]
  exact h (torusCoords U T x)

variable (u₀ : subgroupLie U T) (hreg : ∀ α ∈ adjointRoots U T ⊤, α u₀ ≠ 0)

/-- Positive roots of the adapted base rotate positively at the chamber point. -/
theorem realRoot_pos_of_isPos (i : (complexSub HR).root)
    (hi : i ∈ posRoots PC (adaptedBase U T u₀ hreg)) : 0 < realRoot U T i u₀ := by
  obtain ⟨f, -, hf, hsum⟩ := (adaptedBase U T u₀ hreg).exists_root_eq_sum_int i
  have hh : (adaptedBase U T u₀ hreg).height i = ∑ j ∈ (adaptedBase U T u₀ hreg).support, f j :=
    RootPairing.Base.height_eq_sum hsum
  have hpos : 0 < f := by
    rcases hf with h | h
    · exact h
    · exfalso
      have h1 : (adaptedBase U T u₀ hreg).height i ≤ 0 := by
        rw [hh]; exact Finset.sum_nonpos fun j _ => h.le j
      have h2 : 0 < (adaptedBase U T u₀ hreg).height i :=
        (adaptedBase U T u₀ hreg).isPos_iff.mp ((mem_posRoots _ _ i).mp hi)
      omega
  have h1 : height U T u₀ ((PC).root i) =
      ∑ j ∈ (adaptedBase U T u₀ hreg).support, (f j : ℝ) * height U T u₀ ((PC).root j) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul]
  have h2 : 0 ≤ height U T u₀ ((PC).root i) := by
    rw [h1]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast hpos.le j)
      ((mem_adaptedBase_support U T u₀ hreg j).mp hj).1.le
  rw [height_root] at h2
  exact lt_of_le_of_ne h2 (hreg _ (realRoot_mem U T i)).symm

/-- A torus eigenvector whose real weight is maximal at the chamber point is a highest weight
vector for the adapted base. -/
theorem isHighestWeightVector_repMod (ρ : UnitaryRep U) (v : ρ.V) (hv : v ≠ 0)
    (μ : TorusWeight U T) (lam : Dual ℂ HC) (hlam : Complexifies U T lam μ)
    (heig : ∀ u : subgroupLie U T, repD ρ u.val v = (Complex.I * (μ u : ℂ)) • v)
    (htop : ∀ ν ∈ repWeights T ρ, ν u₀ ≤ μ u₀) :
    IsHighestWeightVector (adaptedBase U T u₀ hreg) lam (toMod ρ v) := by
  refine isHighestWeightVector_of_forall_rootSpace hv
    (cartan_action U T lam _ (real_action U T ρ v lam μ hlam heig)) ?_
  intro α hα x hx
  by_contra hne
  have hw : ∀ h : HR, ⁅((1 : ℂ) ⊗ₜ[ℝ] h.val : LC), ⁅x, (toMod ρ v)⁆⁆ =
      ((PC).root α + lam) (torusReal HR h) • ⁅x, (toMod ρ v)⁆ := by
    intro h
    have h1 : ⁅((1 : ℂ) ⊗ₜ[ℝ] h.val : LC), x⁆ = (PC).root α (torusReal HR h) • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx (torusReal HR h)
    rw [leibniz_lie, h1, smul_lie, real_action U T ρ v lam μ hlam heig h, lie_smul,
      LinearMap.add_apply, add_smul]
  have hmem : realRoot U T α + μ ∈ repWeights T ρ := by
    refine ⟨(⁅x, (toMod ρ v)⁆ : RepMod ρ), hne, fun u => ?_⟩
    have h1 := hw ((torusCoords U T).symm u)
    rw [lie_one_tmul] at h1
    have h2 : ((PC).root α + lam) (torusReal HR ((torusCoords U T).symm u)) =
        Complex.I * ((realRoot U T α + μ) u : ℂ) := ((realRoot_spec U T α).add hlam) u
    rw [h2] at h1
    have e := lieCoords_torusCoords_symm U T u
    exact (congrArg (fun z : U.E => repD ρ z (⁅x, (toMod ρ v)⁆ : RepMod ρ)) e).symm.trans h1
  have h3 := htop _ hmem
  have hp := realRoot_pos_of_isPos U T u₀ hreg α hα
  rw [LinearMap.add_apply] at h3
  linarith

include hreg in
/-- Irreducible unitary representations of a compact simply connected group with the same
highest real weight are isomorphic. -/
theorem exists_intertwiner (ρ ρ' : UnitaryRep U) (hirr : GroupIrreducible U ρ)
    (hirr' : GroupIrreducible U ρ') (v : ρ.V) (v' : ρ'.V) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (μ : TorusWeight U T)
    (heig : ∀ u : subgroupLie U T, repD ρ u.val v = (Complex.I * (μ u : ℂ)) • v)
    (heig' : ∀ u : subgroupLie U T, repD ρ' u.val v' = (Complex.I * (μ u : ℂ)) • v')
    (htop : ∀ ν ∈ repWeights T ρ, ν u₀ ≤ μ u₀) (htop' : ∀ ν ∈ repWeights T ρ', ν u₀ ≤ μ u₀) :
    ∃ e : ρ.V ≃L[ℂ] ρ'.V, ∀ g w, e (ρ.act g w) = ρ'.act g (e w) := by
  obtain ⟨lam, hlam⟩ := exists_complexifies U T μ
  have := isIrreducible_repMod U ρ hirr ⟨⟨v, 0, hv⟩⟩
  have := isIrreducible_repMod U ρ' hirr' ⟨⟨v', 0, hv'⟩⟩
  have h1 := isHighestWeightVector_repMod U T u₀ hreg ρ v hv μ lam hlam heig htop
  have h2 := isHighestWeightVector_repMod U T u₀ hreg ρ' v' hv' μ lam hlam heig' htop'
  let e0 : RepMod ρ ≃ₗ⁅ℂ, LC⁆ RepMod ρ' := lieModuleEquivOfIsHighestWeightVector h1 h2
  let e1 : ρ.V ≃ₗ[ℂ] ρ'.V := e0.toLinearEquiv
  refine ⟨e1.toContinuousLinearEquiv, intertwiner_of_differential ρ ρ' _ fun x w => ?_⟩
  obtain ⟨y, rfl⟩ := (velocity U).surjective x
  have h3 := e0.map_lie ((1 : ℂ) ⊗ₜ[ℝ] y) (toMod ρ w)
  rw [lie_one_tmul, lie_one_tmul] at h3
  exact h3

end Highest

/-! ### The twisted representations -/
section Swap
variable {X : SymmetricSpace} (P : Presentation X)

/-- The representation `g ↦ ρ(σ g)`. -/
def sigmaRep (ρ : UnitaryRep P.group) : UnitaryRep P.group :=
  { toHermitianSpace := ρ.toHermitianSpace
    act := ρ.act.comp P.sigma.toMonoidHom
    unitary := fun h v w => ρ.unitary (P.sigma h) v w
    smooth := ρ.smooth.comp P.sigmaSmooth }

theorem repD_sigmaRep (ρ : UnitaryRep P.group) (x : P.group.E) :
    repD (sigmaRep P ρ) x = repD ρ (dsigma P x) := by
  rw [dsigma_apply]
  exact mfderiv_comp_apply_of_eq _ (ρ.smooth.mdifferentiable (by simp) _)
    (P.sigmaSmooth.mdifferentiable (by simp) _) (map_one P.sigma) _

variable (d : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P))

/-- `ρ_{τ(i)} ≅ ρ_i ∘ σ`. -/
theorem swap_equiv (i : Fin d.rank) : ∃ e : (d.rep i).V ≃L[ℂ] (d.rep (swap P d i)).V,
    ∀ g v, e ((d.rep i).act (P.sigma g) v) = (d.rep (swap P d i)).act g (e v) := by
  have hw : d.weight (swap P d i) (ambientChamberPoint P) = d.weight i (ambientChamberPoint P) := by
    rw [weight_swap, twist_apply, sigmaT_chamber]
  refine exists_intertwiner P.group (ambientTorus P) (ambientChamberPoint P)
    (chamberPoint_regular_ambient P) (sigmaRep P (d.rep i)) (d.rep (swap P d i)) ?_
    (d.irreducible _) (d.vector i) (d.vector _) (d.vector_ne i) (d.vector_ne _)
    (d.weight (swap P d i)) ?_ (d.vector_eq _) ?_ (d.weight_top _)
  · intro W hW
    refine d.irreducible i W fun g v hv => ?_
    have := hW (P.sigma g) v hv
    change (d.rep i).act (P.sigma (P.sigma g)) v ∈ W at this
    rwa [P.invol g] at this
  · intro u
    rw [repD_sigmaRep, weight_swap, twist_apply]
    exact d.vector_eq i (sigmaT P u)
  · intro ν hν
    rw [hw]
    have h1 : twist P ν ∈ repWeights (ambientTorus P) (d.rep i) := by
      obtain ⟨w, hw0, hwe⟩ := hν
      refine ⟨w, hw0, fun u => ?_⟩
      have h2 := hwe (sigmaT P u)
      change repD (sigmaRep P (d.rep i)) (sigmaT P u).val w = _ at h2
      rw [repD_sigmaRep, sigmaT_coe, dsigma_dsigma] at h2
      exact h2
    have h3 := d.weight_top i _ h1
    rwa [twist_apply, sigmaT_chamber] at h3

end Swap

/-! ### The involution data of a fundamental datum -/
section Assembly
variable {X : SymmetricSpace} (P : Presentation X)

/-- The involution data required by `Construction`, for the fundamental list
`List.ofFn d.rep` of a fundamental datum. -/
theorem exists_involutionData
    (d : FundamentalData P.group (ambientTorus P) (ambientChamberPoint P)) :
    ∃ (τ : Equiv.Perm (Fin (List.ofFn d.rep).length)) (q : ℕ)
      (c : Fin q ↪ Fin (List.ofFn d.rep).length),
      Function.Involutive τ ∧
      (∀ i, ∃ e : ((List.ofFn d.rep).get i).V ≃L[ℂ] ((List.ofFn d.rep).get (τ i)).V,
        ∀ g v, e (((List.ofFn d.rep).get i).act (P.sigma g) v) =
          ((List.ofFn d.rep).get (τ i)).act g (e v)) ∧
      (∀ i, i ∈ Set.range c ↔ τ i ∉ Set.range c ∧ τ i ≠ i) ∧
      (representativeIndices c).length = Module.finrank ℝ (torusLie P) := by
  have hlen : (List.ofFn d.rep).length = d.rank := List.length_ofFn
  let τ : Equiv.Perm (Fin (List.ofFn d.rep).length) := (finCongr hlen).symm.permCongr (swap P d)
  have hτ (i) : Fin.cast hlen (τ i) = swap P d (Fin.cast hlen i) := by
    simp [τ, Equiv.permCongr_apply]
  have hinv : Function.Involutive τ := fun i => by
    apply Fin.cast_injective hlen
    rw [hτ, hτ, swap_involutive P d]
  refine ⟨τ, _, complement τ, hinv, fun i => ?_, mem_complement τ hinv, ?_⟩
  · have key : (List.ofFn d.rep).get i = d.rep (Fin.cast hlen i) := by rw [List.get_ofFn]
    have key' : (List.ofFn d.rep).get (τ i) = d.rep (swap P d (Fin.cast hlen i)) := by
      rw [List.get_ofFn, hτ]
    suffices h : ∀ ρ ρ' : UnitaryRep P.group, ρ = d.rep (Fin.cast hlen i) →
        ρ' = d.rep (swap P d (Fin.cast hlen i)) →
        ∃ e : ρ.V ≃L[ℂ] ρ'.V, ∀ g v, e (ρ.act (P.sigma g) v) = ρ'.act g (e v) from
      h _ _ key key'
    rintro ρ ρ' rfl rfl
    exact swap_equiv P d _
  · rw [length_representativeIndices, finrank_torusLie P d]
    refine Fintype.card_congr ((finCongr hlen).subtypeEquiv fun j => ?_)
    rw [finCongr_apply, ← hτ]
    exact Iff.rfl

end Assembly

end InvolutionData
end CartanDetection
