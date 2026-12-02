module
public import CartanDetection.Lib.CasimirTransport
public import CartanDetection.Lib.SpinCasimir
public import CartanDetection.Lib.IsotropyToral

/-! The spin-weight Casimir estimate on the presentation: every signed half-sum of the
rotation speeds of the isotropy torus on 𝔭 satisfies ⟨μ, μ + 2ρ⟩ ≤ ⅛ ∑ ‖[bᵢ,bⱼ]‖². -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)

theorem mem_sigmaEigenspace_neg (x : P.group.E) :
    x ∈ sigmaEigenspace P (-1) ↔ dsigma P x = -x := by
  change dsigma P x - (-1 : ℝ) • x = 0 ↔ _
  rw [neg_one_smul, sub_eq_zero]

def pB : Submodule ℝ (BSpace P) := sigmaEigenspace P (-1)

theorem bracket_fixed_tangent (z x : P.group.E) (hz : z ∈ sigmaEigenspace P 1)
    (hx : x ∈ sigmaEigenspace P (-1)) : groupBracket P.group z x ∈ sigmaEigenspace P (-1) := by
  rw [mem_sigmaEigenspace_one] at hz
  rw [mem_sigmaEigenspace_neg] at hx ⊢
  rw [dsigma_bracket, hz, hx]
  exact (bBracket P z).map_neg x

theorem bracket_tangent_tangent (x y : P.group.E) (hx : x ∈ sigmaEigenspace P (-1))
    (hy : y ∈ sigmaEigenspace P (-1)) : groupBracket P.group x y ∈ sigmaEigenspace P 1 := by
  rw [mem_sigmaEigenspace_neg] at hx hy
  rw [mem_sigmaEigenspace_one, dsigma_bracket, hx, hy]
  exact ((bBracket P (-x)).map_neg y).trans
    ((congrArg Neg.neg (LinearMap.congr_fun ((bBracket P).map_neg x) y)).trans (neg_neg _))

variable {P}

theorem spinWeight_le_bracket {r q : ℕ} (θ : Fin r → Module.Dual ℝ (torusLie P))
    (b : Module.Basis ((Fin r × Bool) ⊕ Fin q) ℝ (sigmaEigenspace P (-1)))
    (hb : ∀ i j, P.B (b i : P.group.E) (b j : P.group.E) = if i = j then 1 else 0)
    (hrot : ∀ i, IsRotationPair (θ i) (b (.inl (i, false)) : P.group.E) (b (.inl (i, true)) : P.group.E))
    (hfix : ∀ (u : torusLie P) (j : Fin q), groupBracket P.group u (b (.inr j)) = 0)
    (ε : Fin r → Bool) (Φ : Finset (Module.Dual ℝ (torusLie P)))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) ∧
      0 < α (chamberPoint P))
    (s : Module.Dual ℝ (torusLie P) → torusLie P)
    (hs : ∀ μ (u : torusLie P), P.B (s μ : P.group.E) (u : P.group.E) = μ u)
    (μ : Module.Dual ℝ (torusLie P)) (hμ : μ = (2 : ℝ)⁻¹ • ∑ i, if ε i then θ i else -θ i) :
    μ (s μ) + ∑ α ∈ Φ, α (s μ) ≤ (8 : ℝ)⁻¹ * ∑ i, ∑ j,
      P.B (groupBracket P.group (b i) (b j)) (groupBracket P.group (b i) (b j)) := by
  classical
  let f (i : (Fin r × Bool) ⊕ Fin q) : pB P := ⟨(b i : P.group.E), (b i).prop⟩
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j => hb i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro z _
    let z' : sigmaEigenspace P (-1) := ⟨z.val, z.prop⟩
    have h1 : (z' : P.group.E) = ∑ i, b.repr z' i • (b i : P.group.E) := by
      have := congrArg Subtype.val (b.sum_repr z')
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hz : z = ∑ i, b.repr z' i • f i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact h1
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e' := OrthonormalBasis.mk hon hsp
  have he' (i) : (e' i : BSpace P) = (b i : P.group.E) := by rw [OrthonormalBasis.coe_mk]
  have hreg : ∀ α ∈ ToralCasimir.roots (bBracket P) (kB P) (tB P), α (chamberPoint P) ≠ 0 := by
    rintro α ⟨h0, x, _, y, _, hx0, hp⟩
    exact chamberRegular P α ⟨h0, x, trivial, y, trivial, hx0, hp⟩
  have h := SpinCasimir.spin_weight_le (p := pB P) e' θ
    (fun i => by rw [he', he']; exact hrot i)
    (fun u j => by rw [he']; exact hfix u j)
    (toralData P) (fun z hz x hx => bracket_fixed_tangent P z x hz hx)
    (fun x hx y hy => bracket_tangent_tangent P x y hx hy)
    (chamberPoint P) hreg Φ (fun α => hΦ α) s (fun μ u => hs μ u) ε μ hμ
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he', he', ← real_inner_self_eq_norm_sq]
  rfl

end CartanDetection
