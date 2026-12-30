module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier

/-! A complete annulus in a single law of two adjacent
reports. A fixed mask selects the fine or coarse symbol at each
site. Additional readings on the two sides may be kept separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset MeasureTheory Reference StatisticalMechanics
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Tier (Route)
open Real (exp log)
open scoped Classical

variable {F C A Y Z : Type} {V U W I S : Finset Site} {i : Site}
    {m n N : ℕ} {d D κ : ℝ}

/-- Equality on the selected levels of a set. -/
def Agrees (W S : Finset Site) (x y : Trace.Pattern (F × C) V) : Prop :=
  ∀ j : ↥V, j.val ∈ W → (j.val ∈ S → (x j).1 = (y j).1) ∧ (j.val ∉ S → (x j).2 = (y j).2)

variable [Nonempty F]

/-- The short record contains the selected annulus, possibly with
the private coarse symbols on fine sites, and may already contain
some information from the center. The long record adds exterior data. -/
structure Test (I W S : Finset Site) (f : Trace.Pattern (F × C) V → Y)
    (a : Trace.Pattern (F × C) V → A) (g : Y → Z) : Prop where
  center : Trace.Local I a
  visible : ∀ x y, g (f x) = g (f y) → Agrees (W \ I) S x y
  short : ∀ x y, (∀ j : ↥V, j.val ∈ I → x j = y j) →
    (∀ j : ↥V, j.val ∈ W \ I → Trace.shown S x j = Trace.shown S y j) → g (f x) = g (f y)
  long : ∀ x y, g (f x) = g (f y) → (∀ j : ↥V, j.val ∉ W → x j = y j) → f x = f y

variable [Fintype F] [Fintype C]

def Bound (p : Trace.Pattern (F × C) V → ℝ) (I W : Finset Site) (E : ℝ) : Prop :=
  ∀ S : Finset Site, ∀ {A Y Z : Type} [Fintype A]
    (f : Trace.Pattern (F × C) V → Y) (a : Trace.Pattern (F × C) V → A) (g : Y → Z),
    Test I W S f a g → Trace.cost univ p f a g ≤ E

variable [MeasurableSpace F] [MeasurableSpace C]

def Wall (z : Letters (F × C)) (d D : ℝ) : Prop :=
  ∀ {V : Finset Site} {i : Site} {m n : ℕ}, 2*m ≤ n → 4 ≤ n → Trace.window n i ⊆ V →
    Bound (entries z V) (Trace.window m i) (Trace.window n i) (D*(1+(n:ℝ))^3*exp (-(d*n)))

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

def Across (d D : ℝ) : ∀ {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F], Route A F → Letters F → Prop
  | _, _, _, _, _, @Route.last _ _ _ _ _ _ _ K, p =>
    ∀ z q, Trace.Link K p z q → Wall z d D
  | _, _, _, _, _, @Route.next _ _ _ _ _ _ _ _ _ _ _ _ K r, p =>
    ∀ z q, Trace.Link K p z q → Wall z d D ∧ Across d D r q

def Complete (r : Route A (Word A m)) (p : Letters A) (d D : ℝ) : Prop :=
  ∀ x, Trace.Packed p x → Across d D r x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
