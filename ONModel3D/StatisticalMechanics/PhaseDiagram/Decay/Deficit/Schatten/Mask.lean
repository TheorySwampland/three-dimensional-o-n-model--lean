module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Norm

/-! Truncations of a matrix by a nested family of positions, slow/triangle.md (1).
Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten


open Matrix

variable {m n : Type}

/-- The rows meet the columns in a chain of sets. The condition is symmetric in
rows and columns. For times `t` of the columns and thresholds `b` of the rows both
`t i ≤ b x` and `t i < b x` are nested. -/
def Nested (r : m → n → Prop) : Prop := ∀ x y i j, r x i → r y j → r x j ∨ r y i

open scoped Classical in
/-- The entries of a matrix at the positions `r`. -/
def mask (r : m → n → Prop) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun x i => if r x i then M x i else 0

theorem Nested.transpose {r : m → n → Prop} (h : Nested r) : Nested fun i x => r x i :=
  fun i j x y hx hy => (h x y i j hx hy).symm

theorem nested_le {α : Type} [LinearOrder α] (t : n → α) (b : m → α) :
    Nested fun x i => t i ≤ b x := fun x y _ _ hx hy =>
  (le_total (b x) (b y)).symm.imp (fun h => hy.trans h) fun h => hx.trans h

theorem nested_lt {α : Type} [LinearOrder α] (t : n → α) (b : m → α) :
    Nested fun x i => t i < b x := fun x y _ _ hx hy =>
  (le_total (b x) (b y)).symm.imp (fun h => hy.trans_le h) fun h => hx.trans_le h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
