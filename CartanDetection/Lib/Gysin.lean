module
public import CartanDetection.Lib.Diagonal

/-! The graph construction of the cohomological Gysin map for an oriented compact source.
Use the factor order X × M; slant is on the right against [M]. -/
@[expose] public section
noncomputable section
open DirectSum CategoryTheory MonoidalCategory
namespace CartanDetection
namespace Gysin
variable {M : Type} [TopologicalSpace M] {X : SymmetricSpace} (f : C(M, X.M))

/-- Pull the diagonal class back along (x,y) ↦ (x,f(y)). -/
def graphClass : Cohomology (X.M × M) X.dim :=
  TopCat.singularCohomologyMap (R := QCoeff) (k := ℚ) (M := QCoeff)
    (TopCat.ofHom (show C(X.M × M, X.M × X.M) from
      ⟨fun z => (z.1, f z.2), continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩))
    X.dim (Diagonal.kernel X)

/-- pr₂*α ∪ [Γ_f], linear in the homogeneous input. The order here matters for the
base-first convention on products. -/
def graphCup (p : ℕ) : Cohomology M p →ₗ[ℚ] Cohomology (X.M × M) (p + X.dim) :=
  (((TopCat.of (X.M × M)).singularCup ℚ (λ_ QCoeff).inv (λ_ QCoeff).hom
    p X.dim _ rfl).flip (graphClass f)).comp
      (TopCat.singularCohomologyMap (R := QCoeff) (k := ℚ) (M := QCoeff)
        (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(X.M × M, M))) p).hom

/-- Integrate against the given fundamental cycle. The degree shift is dim X − dim M;
degrees below the fibre dimension vanish by the definition of right slant. -/
def integral {m : ℕ} (z : RationalHomology M m) : Total M →ₗ[ℚ] Total X.M :=
  (rightSlant X.M M m z).comp <| DirectSum.toModule ℚ ℕ _ fun p =>
    (DirectSum.lof ℚ ℕ _ (p + X.dim)).comp (graphCup f p)

theorem integral_of {m : ℕ} (z : RationalHomology M m) (p : ℕ) (a : Cohomology M p) :
    integral f z (DirectSum.of _ p a) =
      rightSlant X.M M m z (DirectSum.of _ (p + X.dim) (graphCup f p a)) := by
  change integral f z (DirectSum.lof ℚ ℕ _ p a) = _
  rw [integral, LinearMap.comp_apply, DirectSum.toModule_lof]
  rfl

theorem integral_pure {m : ℕ} (z : RationalHomology M m) (p : ℕ) (a : Cohomology M p) :
    integral f z (DirectSum.of _ p a) ∈
      LinearMap.range (DirectSum.lof ℚ ℕ (Cohomology X.M) (p + X.dim - m)) := by
  rw [integral_of]
  exact rightSlant_pure ..

end Gysin
end CartanDetection
