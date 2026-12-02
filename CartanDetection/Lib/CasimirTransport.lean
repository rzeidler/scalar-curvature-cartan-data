module
public import CartanDetection.Lib.FullAction
public import CartanDetection.Lib.ToralCasimir
public import CartanDetection.Lib.CoverLie
public import CartanDetection.Lib.IsotropyToral
public import CartanDetection.Lib.IsotropyTorus

/-! Transport the abstract Casimir bound to the full coefficient action of the spin cover:
the Lie algebra of G with the presentation metric, 𝔨 and the Lie algebra of the maximal
isotropy torus satisfy the hypotheses of `ToralCasimir`. -/
@[expose] public section
noncomputable section
open Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff InnerProductSpace
namespace CartanDetection
variable {X : SymmetricSpace} (P : Presentation X)
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

/-- The Lie algebra of G as an inner product space for the presentation metric. -/
def BSpace (P : Presentation X) : Type := P.group.E

/-- The presentation metric as a bilinear form on the model space. -/
def metricForm : LinearMap.BilinForm ℝ P.group.E := P.B

@[reducible] def bGroup : AddCommGroup (BSpace P) := inferInstanceAs (AddCommGroup P.group.E)
@[reducible] def bModule : @Module ℝ (BSpace P) _ (bGroup P).toAddCommMonoid :=
  inferInstanceAs (Module ℝ P.group.E)

def bCore : @InnerProductSpace.Core ℝ (BSpace P) _ (bGroup P) (bModule P) :=
  letI := bGroup P
  letI := bModule P
  { inner := fun x y => metricForm P x y
    conj_inner_symm := fun x y => P.symmB y x
    re_inner_nonneg := fun x => by
      by_cases h : x = 0
      · exact le_of_eq ((congrArg (fun v : P.group.E => metricForm P v v) h).trans
          (LinearMap.map_zero₂ (metricForm P) 0)).symm
      · exact (P.posB x h).le
    add_left := fun x y z => LinearMap.map_add₂ (metricForm P) x y z
    smul_left := fun x y r => LinearMap.map_smul₂ (metricForm P) r x y
    definite := fun x hx => by
      by_contra h
      exact (P.posB x h).ne' hx }

instance : NormedAddCommGroup (BSpace P) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (BSpace P) _ (bGroup P) (bModule P) (bCore P)
instance : InnerProductSpace ℝ (BSpace P) :=
  @InnerProductSpace.ofCore ℝ (BSpace P) _ (bGroup P) (bModule P)
    (@InnerProductSpace.Core.toCore ℝ (BSpace P) _ (bGroup P) (bModule P) (bCore P))
instance : FiniteDimensional ℝ (BSpace P) := inferInstanceAs (FiniteDimensional ℝ P.group.E)

theorem bInner (x y : BSpace P) : ⟪x, y⟫_ℝ = metricForm P x y := rfl

/-- The group bracket as a bilinear map on the model space. -/
def bracketForm : P.group.E →ₗ[ℝ] P.group.E →ₗ[ℝ] P.group.E :=
  LinearMap.mk₂ ℝ (fun x y => groupBracket P.group x y)
    (fun x y z => add_lie (L := GroupLieAlgebra (model P.group.E) P.group.G)
      (M := GroupLieAlgebra (model P.group.E) P.group.G) x y z)
    (fun c x y => smul_lie (R := ℝ) (L := GroupLieAlgebra (model P.group.E) P.group.G)
      (M := GroupLieAlgebra (model P.group.E) P.group.G) c x y)
    (fun x y z => lie_add (L := GroupLieAlgebra (model P.group.E) P.group.G)
      (M := GroupLieAlgebra (model P.group.E) P.group.G) x y z)
    (fun c x y => lie_smul (R := ℝ) (L := GroupLieAlgebra (model P.group.E) P.group.G)
      (M := GroupLieAlgebra (model P.group.E) P.group.G) c x y)

def bBracket : BSpace P →ₗ[ℝ] BSpace P →ₗ[ℝ] BSpace P := bracketForm P

theorem bBracket_apply (x y : BSpace P) : bBracket P x y = groupBracket P.group x y := rfl

def kB : Submodule ℝ (BSpace P) := sigmaEigenspace P 1
def tB : Submodule ℝ (BSpace P) := torusLie P

theorem toralData : ToralCasimir.ToralData (bBracket P) (kB P) (tB P) where
  skew x y := groupBracket_skew P x y
  jacobi x y z := leibniz_lie (show GroupLieAlgebra (model P.group.E) P.group.G from x)
    (show GroupLieAlgebra (model P.group.E) P.group.G from y)
    (show GroupLieAlgebra (model P.group.E) P.group.G from z)
  inv x y z := metric_bracket P x y z
  tk := torusLie_le P
  closed x hx y hy := bracket_mem_fixed P x y hx hy
  abelian x hx y hy := torusLie_abelian P x y hx hy
  central x hx hc := torusLie_central P x hx hc

variable {P}

/-- The metric Casimir of the full coefficient action is bounded above by any bound on
⟨μ, μ + 2ρ⟩ valid for all its torus weights μ. -/
theorem metricCasimir_le (D : CartanDatum P) (Φ : Finset (Module.Dual ℝ (torusLie P)))
    (hΦ : ∀ α, α ∈ Φ ↔ α ∈ adjointRoots P.group (isotropyTorus P) (sigmaEigenspace P 1) ∧
      0 < α (chamberPoint P))
    (s : Module.Dual ℝ (torusLie P) → torusLie P)
    (hs : ∀ μ (u : torusLie P), P.B (s μ : P.group.E) (u : P.group.E) = μ u) (c : ℝ)
    (hc : ∀ μ : Module.Dual ℝ (torusLie P),
      (∃ v : (fullSpace D).V, v ≠ 0 ∧ ∀ (u : torusLie P) (w : (spinCover P).H.E),
        coverD P w = (u : P.group.E) → infinitesimal D w v = (Complex.I * (μ u : ℂ)) • v) →
      μ (s μ) + ∑ α ∈ Φ, α (s μ) ≤ c) :
    ((c : ℂ) • (1 : (fullSpace D).Op) - metricCasimir D).IsPositive := by
  classical
  obtain ⟨g, hg⟩ := (coverD P).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coverD_injective P))
  let R : BSpace P →ₗ[ℝ] (fullSpace D).Op := (infinitesimal D).toLinearMap ∘ₗ g
  have hRc (w : (spinCover P).H.E) : R (coverD P w) = infinitesimal D w :=
    congrArg (infinitesimal D) (DFunLike.congr_fun hg w)
  have hk (x : BSpace P) (hx : x ∈ kB P) : ∃ w, coverD P w = x := by
    have h : x ∈ LinearMap.range (coverD P).toLinearMap := (range_coverD P) ▸ hx
    exact h
  have hR : ∀ x ∈ kB P, ∀ y ∈ kB P, R (bBracket P x y) = R x * R y - R y * R x := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := hk x hx
    obtain ⟨b, rfl⟩ := hk y hy
    have e : bBracket P (coverD P a) (coverD P b) = coverD P (groupBracket _ a b) :=
      (coverD_bracket P a b).symm
    refine (congrArg R e).trans ((hRc _).trans ((infinitesimal_bracket D a b).trans ?_))
    rw [hRc, hRc]
  have hsk : ∀ x ∈ kB P, ∀ v w : (fullSpace D).V, ⟪R x v, w⟫_ℂ = -⟪v, R x w⟫_ℂ := by
    intro x hx v w
    obtain ⟨a, rfl⟩ := hk x hx
    rw [hRc]
    exact infinitesimal_skew D a v w
  let mb := (metricBasis P).val
  let f (i : Fin (spinCover P).H.dim) : kB P := ⟨coverD P (mb i), coverD_mem P _⟩
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j => by
    change P.B (coverD P (mb i)) (coverD P (mb j)) = _
    rw [coverD_apply, coverD_apply]
    exact (metricBasis P).prop i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro z _
    obtain ⟨w, hw⟩ := hk z.val z.prop
    have hz : z = ∑ i, mb.repr w i • f i := by
      have h1 : coverD P w = ∑ i, mb.repr w i • coverD P (mb i) := by
        conv_lhs => rw [← mb.sum_repr w]
        simp only [map_sum, map_smul]
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact hw.symm.trans h1
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := OrthonormalBasis.mk hon hsp
  have hcas : ToralCasimir.casimir R b = metricCasimir D := by
    unfold ToralCasimir.casimir metricCasimir
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    rw [OrthonormalBasis.coe_mk]
    change R (coverD P (mb i)) * R (coverD P (mb i)) = _
    rw [hRc, pow_two]
  have hreg : ∀ α ∈ ToralCasimir.roots (bBracket P) (kB P) (tB P), α (chamberPoint P) ≠ 0 := by
    rintro α ⟨h0, x, _, y, _, hx0, hp⟩
    exact chamberRegular P α ⟨h0, x, trivial, y, trivial, hx0, hp⟩
  have h := ToralCasimir.casimir_le R (toralData P) hR hsk b (chamberPoint P) hreg Φ
    (fun α => hΦ α) s (fun μ u => hs μ u) c (fun μ hμ => by
      obtain ⟨v, hv0, hv⟩ := hμ
      exact hc μ ⟨v, hv0, fun u w hw => by rw [← hRc, hw]; exact hv u⟩)
  rw [hcas] at h
  exact h

end CartanDetection
