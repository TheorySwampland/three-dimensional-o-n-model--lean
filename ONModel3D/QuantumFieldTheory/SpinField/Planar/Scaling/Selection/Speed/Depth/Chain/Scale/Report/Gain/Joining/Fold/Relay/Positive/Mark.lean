module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late

/-! Assign each tested mark its original child or parent experiment.
The two assignments use the same outer record, with the parent site
recovered from the child label and the insertion displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Finset Real PowerSeries WordJet
open TreeJet (Model Kernel)
open TreeJet.Entry (sample support)
open TreeJet.Layout (sensor)
open Layout (Readout)
open Exchange.Cost (Rate)
open Exchange.Lift (read at_site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Restore.Terminal (normalized onParent)
open Wedge (tolerance)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j k : ℕ} {n : ℤ} {ρ : Spacing} {p z : Site}
    (K : Channel (width m) A) (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (x : X) (s : ℕ) (t : Rate k)

local notation "S" => Layout.domain m j
local notation "u" => (-(j:ℤ))
local notation "d" => tolerance k
local notation "P" => reading Q

def child (N : ℕ) (ρ : Spacing) : Readout A Direction m N j ρ := fun a =>
  if e : support K (sensor m N ρ j a) ⊆ S then
    if hy : a.1 ∈ S then
      P (sample K _ e) (Expense.pointKernel _ ⟨a.1,hy⟩) k (t.s j) d (t.B j)
        (read lab (divisor lab U s u x a.2.1) a.2.2)
    else 0
  else 0

def raised (N : ℕ) (ρ : Spacing) (p : Site) (n₀ : ℕ) : Readout A Direction m N j ρ := fun a =>
  if e : support K (sensor m N ρ j a) ⊆ S then
    let y := coarse m p a.1
    if hy : support K (0,{y}) ⊆ S then
      P (sample K _ e) (sample K _ hy) k (t.s j) d (t.B j)
        (at_site y (read lab (divisor lab U s (u+1) x n₀) a.2.2))
    else 0
  else 0

variable {a : Signal.Mark}

theorem child_eq (e : support K (sensor m N ρ j a) ⊆ S) (hy : a.1 ∈ S) :
    child K Q lab U x s t N ρ a =
      P (sample K _ e) (Expense.pointKernel _ ⟨a.1,hy⟩) k (t.s j) d (t.B j)
        (read lab (divisor lab U s u x a.2.1) a.2.2) := by
  simp only [child,dite_eq_left e,dite_eq_left hy]

theorem raised_eq (n₀ : ℕ) (e : support K (sensor m N ρ j a) ⊆ S)
    (hy : support K (0,{z}) ⊆ S) (hp : coarse m p a.1 = z) :
    raised K Q lab U x s t N ρ p n₀ a =
      P (sample K _ e) (sample K _ hy) k (t.s j) d (t.B j)
        (at_site z (read lab (divisor lab U s (u+1) x n₀) a.2.2)) := by
  subst z
  simp only [raised,dite_eq_left e,dite_eq_left hy]

variable [MeasurableSpace A] {U s} {q : Letters A}

theorem read_zero (he : ∀ T, Profile.base ∘ Profile.test U s n («S» := T) = Meet.Mixing.mean q T)
    (n₀ : ℕ) (i : Fin 2) :
    (fun z => coeff 0 (read lab (divisor lab U s n x n₀) i z)) = normalized lab q n₀ i := by
  funext z
  rw [Exchange.Lift.read,coeff_C_mul,divisor_zero he]
  rfl

theorem raised_zero (he : ∀ T, Profile.base ∘ Profile.test U s n («S» := T) = Meet.Mixing.mean q T)
    (n₀ : ℕ) (i : Fin 2) (y : Site) :
    (fun z => coeff 0 (at_site y (read lab (divisor lab U s n x n₀) i) z)) = onParent lab q n₀ i y := by
  funext z
  exact congrFun (read_zero lab x he n₀ i) (z ⟨y,mem_singleton_self _⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
