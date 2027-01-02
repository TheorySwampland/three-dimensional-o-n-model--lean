module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Arm

/-! The coarse observable is a single original block measurement. Only the fine cylinder used to read it depends on the chosen child, through a support proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet WordJet Real Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open TreeJet.Layout (diameter outer)
open Relay.Positive (divisor)
open Survey (extentBox)
open Exchange.Lift (read at_site)
open Exchange.Cost (Rate)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s n₀ k P : ℕ} {ρ : Spacing} {a b : Signal.Mark}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {p : Rate k}

local notation "S" => box (extentBox m j)
local notation "t" => (-(j:ℤ))

structure Parent (m : ℕ) (a b : Signal.Mark) : Prop where
  close : ‖a.1-width m • b.1‖ ≤ 2*(width m:ℝ)
  length : b.2.1 = a.2.1 / width m
  color : b.2.2 = a.2.2

theorem Near.parent (h : Near m a b) : Parent m a (common m a b) :=
  ⟨h.left,rfl,rfl⟩

theorem Near.other (h : Near m a b) : Parent m b (common m a b) := by
  rw [h.common_comm]
  exact h.symm.parent

theorem Place.at_parent (u : Place m j n₀ ρ a) (v : Parent m a b) :
    Exchange.Relay.Location m j (diameter ρ a) b a := by
  refine ⟨u.position,v.close,⟨?_,?_,u.wide⟩,u.child.upper,u.space⟩
  · rw [v.length]
    exact Nat.mul_div_le _ _
  rw [v.length]
  exact Nat.lt_mul_div_succ _ (width_pos m)

def direct (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : Signal.Mark) :=
  read lab (divisor lab U s (-(j:ℤ)) x a.2.1) a.2.2

def previous (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (b : Signal.Mark) :=
  at_site b.1 (read lab (divisor lab U s (-(j:ℤ)+1) x b.2.1) b.2.2)

def word {ι : Type} [Fintype ι] (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ι → Signal.Mark)
    {T : Finset Site} (h : ∀ i, (a i).1 ∈ T) (y : ↥T → A) : Direction :=
  ∏ i, direct lab U s j x (a i) (y ⟨(a i).1,h i⟩)

def raw {ι : Type} [Fintype ι] (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ι → Signal.Mark)
    {T : Finset Site} (h : ∀ i, (a i).1 ∈ T) : Direction :=
  Lag.read U s j x (word lab U s j x a h)

theorem raw_table {ι : Type} [Fintype ι] (hb : Baseline U s t) (a : ι → Signal.Mark)
    {T : Finset Site} (h : ∀ i, (a i).1 ∈ T) :
    raw lab U s j x a h = (table hb T x).law (word lab U s j x a h) := rfl

theorem raw_same [Nonempty A] {ι : Type} [Fintype ι]
    (hb : Baseline U s t) (hu : Consistent U s t) (a : ι → Signal.Mark)
    {T Z : Finset Site} (h : ∀ i, (a i).1 ∈ T) (g : ∀ i, (a i).1 ∈ Z) :
    raw lab U s j x a h = raw lab U s j x a g :=
  Exchange.Lift.same hb hu x (f := word lab U s j x a h) (g := word lab U s j x a g) fun _ => rfl

variable [Nonempty A]

def test (hc : Meet.Mixing.Interior K) (Q : Model (↥S → A))
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (p : Rate k)
    (u : Place m j n₀ ρ a) (v : Parent m a b) : Prop :=
  let T := u.position.read hc
  ∃ f g, Exchange.Projection.Pair Q T (↑(outer m j (diameter ρ a) a.1))
    k (p.r j) (p.s j) (p.M j) (p.B j) (p.η j) (p.E j)
    (report (Expense.pointKernel A ⟨a.1,u.position.point⟩) (direct lab U s j x a))
    (report (Entry.sample K (0,{b.1}) ((u.at_parent v).actual hc).letter.within)
      (previous lab U s j x b)) f g ∧
    Q.fare T k (p.s j) (f-g) ≤ 506*(p.B j)^5*p.E j

structure Calibrated (hc : Meet.Mixing.Interior K) (hb : Baseline U s t)
    (lab : Fin 2 → A → ℝ) (x : X) (p : Rate k) (n₀ P : ℕ) (ρ : Spacing) : Prop where
  late : p.Late j
  small : Bundle.Small p P j
  light : StableLaw K (Layout.budget m 1) j k (p.s j) (Wedge.tolerance k) (p.τ j)
    (table hb (box (extentBox m j)) x)
  point : ∀ {a b}, ∀ u : Place m j n₀ ρ a, ∀ v : Parent m a b,
    test hc (table hb (box (extentBox m j)) x) lab U s x p u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
