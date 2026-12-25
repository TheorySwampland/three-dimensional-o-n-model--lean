module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Definition

/-! Finite symmetric graphs with a site mirror. The internal graph keeps
only bonds with both endpoints strictly on the chosen side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} (F : Position.Fold I) (g : Graph I E)

def near (i : I) : Prop := F.level i < 0

instance (i : I) : Decidable (near F i) := inferInstanceAs (Decidable (F.level i < 0))

def interior : Graph I E where
  left := g.left
  right := g.right
  coupling e := if near F (g.left e) ∧ near F (g.right e) then g.coupling e else 0
  nonneg e := ite_nonneg (g.nonneg e) le_rfl

def Supported (P : Pay I) : Prop :=
  ∀ A B : I → I → ℝ, (∀ i j, near F i → near F j → A i j = B i j) → P A = P B

variable [Fintype E]

structure Symmetric : Prop where
  side : ∀ e, F.commonSide (g.left e) (g.right e)
  reflect : ∀ K : I → I → ℝ, (∀ i j, K i j = K j i) →
    ∑ e, g.coupling e * K (F.mirror (g.left e)) (F.mirror (g.right e)) =
      ∑ e, g.coupling e * K (g.left e) (g.right e)

variable [Fintype I]

def difference (i j : I) : ℝ := response g 1 i j - response g 1 i (F.mirror j)

/-- Tested form of the finite mirror inequality. Diagonal coefficients may
have either sign since the pointwise radius identity is exact. -/
def Comparison : Prop :=
  ∀ (c : ℝ) (P : Pay I), Supported F P → Admissible P → Lower (interior F g) c P →
    0 ≤ c + P (difference F g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
