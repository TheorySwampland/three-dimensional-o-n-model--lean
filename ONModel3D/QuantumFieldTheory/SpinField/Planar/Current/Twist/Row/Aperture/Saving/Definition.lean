module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read

/-! Two positive labels in each of two independent copies. Each
initial pair stops at its own first exits with the arrival times
unread. The two continuations then share the product of the
remaining clocks. The second test inspects the two expenditures
of the first pair separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

abbrev Flight (I : Type) := List I × I

abbrev Test (I : Type) := (I → ℝ) → (I → ℝ) → (I → ℝ) → Prop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E)

def First (D : I → Prop) (a : I) (e : Flight I) : Prop :=
  (e.1 ++ [e.2]).head? = some a ∧ (∀ i ∈ e.1, D i) ∧ ¬ D e.2

def move (u : List I) (F : Reading I) (p : I → ℝ) :=
  integrate u (Z g * F) p / Z g p

def step (D : I → Prop) (a : I) (q : I → ℝ) (f : Flight I → Reading I) :=
  ∑' e : Flight I, if First D a e then
    bare g a e.2 (e.1 ++ [e.2]) * move g e.1 (f e) q else 0

def two (D : I → Prop) (a : I × I) (q : I → ℝ)
    (F : I × I → (I → ℝ) → Reading I) :=
  step g D a.1 q fun e r => step g D a.2 r fun f s => F (e.2,f.2) r s

def pair (a : I × I) : I → ℕ := Pi.single a.1 1 + Pi.single a.2 1

def read (q : I → ℝ) (a b : I → ℕ) := ENNReal.ofReal (Sector.residual g q a b)

def inner (D : I → Prop) (x y : I)
    (F : I × I → I × I → (I → ℝ) → Reading I) :=
  two g D (x,x) 1 fun z _ p => two g D (y,y) 1 fun w _ q => F z w p q

def forward (D : I → Prop) (x y : I) (U V : I × I) :=
  inner g D x y fun z w p q =>
    read g (p*q) (pair z + pair w) (pair U + pair V)

def screened (D H : I → Prop) (T : Test I) (x y : I)
    (F : I × I → I × I → Reading I) :=
  inner g D x y fun z w p q =>
    two g H z (p*q) fun z' r s => if T (p*q) r s then F z' w s else 0

def backward (D H : I → Prop) (T : Test I) (x y : I) (U V : I × I) :=
  screened g D H T x y fun z w s =>
    read g s (pair z + pair V) (pair w + pair U)

def common (D H : I → Prop) (T : Test I) (x y : I) (U V : I × I) :=
  screened g D H T x y fun z w s =>
    read g s (pair z) (pair U) * read g s (pair w) (pair V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
end
