module
public import CartanDetection.Lib.Roots

/-! The Cartan map of a symmetric presentation. -/
@[expose] public section
noncomputable section
namespace CartanDetection

attribute [instance] Presentation.simplyConnected

/-- Descent of the Cartan map gK ↦ g σ(g)⁻¹ through the quotient projection. -/
def cartanMap {X : SymmetricSpace} (P : Presentation X) :
    {c : C(X.M, P.group.G) // ∀ g, c (P.proj g) = g * (P.sigma g)⁻¹} := by
  let π : C(P.group.G, X.M) := ⟨P.proj, P.projSmooth.continuous⟩
  have hπ : Topology.IsQuotientMap π :=
    .of_surjective_continuous P.onto π.continuous
  let F : C(P.group.G, P.group.G) :=
    ⟨fun g => g * (P.sigma g)⁻¹, continuous_id.mul P.sigmaSmooth.continuous.inv⟩
  have hf : Function.FactorsThrough F π := by
    intro g h e
    have he := (P.fiber g h).mp e
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at he
    change g * (P.sigma g)⁻¹ = h * (P.sigma h)⁻¹
    simp [he, mul_assoc]
  exact ⟨hπ.lift F hf, fun g => DFunLike.congr_fun (hπ.lift_comp F hf) g⟩

end CartanDetection
