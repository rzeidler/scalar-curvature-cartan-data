module
public import CartanDetection.Lib.ConstructionAssembly

/-! The constructed Cartan datum: the fundamental representations for the
maximal torus of `G` containing `T_K`, the involution of the fundamental list induced by `σ`,
one odd factor from each two-element orbit, and the graded coefficient module obtained from the
expansion of the restricted character Jacobian into Weyl numerators of `K`. -/
@[expose] public section
noncomputable section
namespace CartanDetection

/-- The chosen construction together with the data used in the weight-hull inclusion. -/
def constructionData {X : SymmetricSpace} (P : Presentation X) : ConstructionData P :=
  Classical.choice (exists_construction P)

/-- The constructed Cartan datum. -/
def construction {X : SymmetricSpace} (P : Presentation X) : Construction P :=
  (constructionData P).toConstruction

end CartanDetection
