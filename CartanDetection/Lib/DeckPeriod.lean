module
public import TauCeti.Topology.Algebra.GroupAction.Cutoff
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.RepresentationTheory.Compact.Averaging
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.Topology.Compactness.LocallyCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch

/-! Real periods of a discrete central covering kernel extend to continuous real
characters of the total group if the base is compact. A cutoff gives a continuous
primitive with the prescribed changes under deck transformations. Average its increments
against Haar probability downstairs, which enforces exact additivity. -/
@[expose] public section
noncomputable section
open Set Function TauCeti Topology
open scoped Pointwise
namespace CartanDetection.DeckPeriod
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [T2Space G] [T2Space H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [LocallyCompactSpace G] [CompactSpace H] (q : G →ₜ* H) (hq : IsOpenMap q) (hs : Surjective q)
variable [DiscreteTopology (q.toMonoidHom.ker)]
include hq hs

omit [T2Space G] [T2Space H] [IsTopologicalGroup H] in
theorem cutoff : ∃ c : G → ℝ, Continuous c ∧ TauCeti.MulAction.IsCutoff (q.toMonoidHom.ker) c := by
  obtain ⟨K,hK,hcov⟩ := hq.exists_isCompact_subset_image isCompact_univ hs.range_eq.ge
  obtain ⟨b,hb,_,hcomp,h01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hfin := fun (T : Set G) (hT : IsCompact T) =>
    (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul (q.toMonoidHom.ker) G)) hT hcomp
  have hit (x : G) : ∃ n : (q.toMonoidHom.ker), b (n • x) ≠ 0 := by
    obtain ⟨k,hk,he⟩ := hcov (mem_univ (q x))
    let n : (q.toMonoidHom.ker) := ⟨k*x⁻¹,by show q (k*x⁻¹) = 1; simp [he]⟩
    exact ⟨n,by change b (k*x⁻¹*x) ≠ 0; rw [inv_mul_cancel_right,hb hk]; exact one_ne_zero⟩
  have hpos := fun x => TauCeti.MulAction.finsum_apply_smul_pos (G := (q.toMonoidHom.ker)) (fun x => (h01 x).1) (fun {_} h => hfin _ h) (hit x)
  refine ⟨_,b.continuous.div (continuous_finsum (fun n : (q.toMonoidHom.ker) => b.continuous.comp (continuous_const_smul n))
    (TauCeti.MulAction.locallyFinite_support_apply_smul (fun {_} h => hfin _ h))) (fun x => (hpos x).ne'),?_⟩
  exact TauCeti.MulAction.isCutoff_div_finsum (fun x => (h01 x).1) (fun {_} h => hfin _ h) hit

omit [T2Space G] [T2Space H] [IsTopologicalGroup H] in
theorem primitive (χ : (q.toMonoidHom.ker) →* Multiplicative ℝ) : ∃ F : C(G,ℝ), ∀ (m : (q.toMonoidHom.ker)) x,
    F (m.val*x) = F x + (χ m).toAdd := by
  obtain ⟨c,hc,h⟩ := cutoff q hq hs
  let w (n : (q.toMonoidHom.ker)) : ℝ := (χ n).toAdd
  let k (x : G) (n : (q.toMonoidHom.ker)) := c (n • x) * (-w n)
  let F (x : G) := ∑ᶠ n, k x n
  have hF : Continuous F := continuous_finsum (fun n => (hc.comp (continuous_const_smul n)).mul continuous_const)
    (h.locallyFinite_support.subset fun n _ hx => left_ne_zero_of_mul hx)
  refine ⟨⟨F,hF⟩,fun m x => ?_⟩
  have eq (n : (q.toMonoidHom.ker)) : k (m.val*x) n = k x (n*m) + c ((n*m) • x) * w m := by
    have hw : w (n*m) = w n + w m := congrArg Multiplicative.toAdd (map_mul χ n m)
    simp only [k,hw,mul_smul]; change c (n • (m • x)) * (-w n) = c (n • (m • x)) * _ + c (n • (m • x)) * _; ring
  change (∑ᶠ n, k (m.val*x) n) = F x + w m
  calc
    _ = ∑ᶠ n, (k x n + c (n • x) * w m) := finsum_eq_of_bijective (Equiv.mulRight m) (Equiv.mulRight m).bijective eq
    _ = F x + (∑ᶠ n : (q.toMonoidHom.ker), c (n • x)) * w m := by
      rw [finsum_mul, finsum_add_distrib]
      · exact (h.hasFiniteSupport x).subset fun _ hx => left_ne_zero_of_mul hx
      · exact (h.hasFiniteSupport x).subset fun _ hx => left_ne_zero_of_mul hx
    _ = _ := by rw [h.finsum_smul_eq_one,one_mul]

omit [T2Space G] [T2Space H] in
/-- Haar-average the change of the primitive under right translations. Centrality is
used only at the end, to read off this homomorphism on the kernel. -/
theorem extend (hz : q.toMonoidHom.ker ≤ Subgroup.center G) (χ : q.toMonoidHom.ker →* Multiplicative ℝ) :
    ∃ f : G →ₜ* Multiplicative ℝ, ∀ n : q.toMonoidHom.ker, f n.val = χ n := by
  obtain ⟨F,hF⟩ := primitive q hq hs χ
  let lift (y : H) := (hs y).choose
  let d (x : G × H) := F (lift x.2 * x.1) - F (lift x.2)
  have hd (b a : G) : d (b,q a) = F (a*b) - F a := by
    let n : q.toMonoidHom.ker := ⟨lift (q a)*a⁻¹,by show q (_ * _) = 1; simp [(hs (q a)).choose_spec,lift]⟩
    have he : lift (q a) = n.val*a := (inv_mul_cancel_right ..).symm
    change F (lift _ * b) - F (lift _) = _
    rw [he,mul_assoc,hF,hF]; ring
  let Q := Prod.map (id : G → G) q
  have hQ : IsOpenQuotientMap Q := ⟨surjective_id.prodMap hs, continuous_id.prodMap q.continuous,IsOpenMap.id.prodMap hq⟩
  have he : d ∘ Q = fun x : G × G => F (x.2*x.1) - F x.2 := funext fun x => hd x.1 x.2
  let D : C(G × H,ℝ) := ⟨d,hQ.isQuotientMap.continuous_iff.mpr (he ▸ (F.continuous.comp
    (continuous_snd.mul continuous_fst)).sub (F.continuous.comp continuous_snd))⟩
  let k := D.curry
  have hk (b a : G) : k b (q a) = F (a*b) - F a := hd _ _
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let μ := haarAverage H (𝕜 := ℝ) (V := ℝ)
  have hmul (g h : G) : k (g*h) = k g + (k h).comp (ContinuousMap.mulRight (q g)) := by
    ext y
    obtain ⟨a,rfl⟩ := hs y
    change k (g*h) (q a) = k g (q a) + k h (q a * q g)
    rw [← map_mul,hk,hk,hk,mul_assoc]; ring
  let f : G →ₜ* Multiplicative ℝ :=
    { toFun g := Multiplicative.ofAdd (μ (k g))
      map_one' := by
        have : k 1 = 0 := by ext y; obtain ⟨a,rfl⟩ := hs y; rw [hk,mul_one,sub_self]; rfl
        exact congrArg Multiplicative.ofAdd (this ▸ μ.map_zero)
      map_mul' g h := by
        change μ (k (g*h)) = μ (k g) + μ (k h)
        rw [hmul,map_add]; exact congrArg (μ (k g) + ·) (haarAverage_comp_mulRight ..)
      continuous_toFun := μ.continuous.comp k.continuous }
  refine ⟨f, fun n => ?_⟩
  have heq : k n.val = ContinuousMap.const H (χ n).toAdd := by
    ext y
    obtain ⟨a,rfl⟩ := hs y
    rw [hk,Subgroup.mem_center_iff.mp (hz n.prop) a,hF]
    simp
  change μ (k n.val) = (χ n).toAdd
  rw [heq]; exact haarAverage_const ..

end CartanDetection.DeckPeriod
