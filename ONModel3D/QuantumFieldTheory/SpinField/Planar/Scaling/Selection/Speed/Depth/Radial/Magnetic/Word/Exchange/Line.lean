module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Description

/-! The slot is defined before any positivity assumption. The measured panel identifies it with the normalized magnetic table on the retained labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

structure Line (A X : Type) [MeasurableSpace A] where
  panel : Panel A
  time : ℕ
  layer : ℤ
  law : Letters A
  shift : X
  source : ℝ
  target : ℝ

namespace Line

variable (w : Line A X) (U : ℤ → Reference.Expansion ℕ A X)

abbrev test := Profile.test (S := w.panel.sites) U w.time w.layer
abbrev input := base ∘ w.test U
abbrev output := mean w.law w.panel.sites

def Valid := w.panel.Positive (w.input U) ∧ w.panel.Positive w.output

def table (h : w.Valid U) :=
  (w.panel.ordinary (w.test U) w.output (Profile.test_graded U w.time w.layer) h.1 h.2).table w.shift

def slot (B : ℝ) : Meet.Graph.Slot where
  series := w.panel.series (w.test U) w.shift
  prediction := w.panel.total w.output
  actual := w.target
  cost := 2 * (2*(2*B))^(w.panel.legs.card+1)

theorem verified (h : w.Valid U) (B : ℝ) :
    Meet.Graph.magnetic (w.table U h) w.target (2*B) = w.slot U B := by
  have hs := w.panel.slot (w.test U) w.output (Profile.test_graded U w.time w.layer)
    h.1 h.2 w.shift w.target (2*B)
  have hp := w.panel.end_total (w.test U) w.output (Profile.test_graded U w.time w.layer)
    h.1 h.2 w.shift
  unfold table Meet.Graph.magnetic slot
  dsimp only [Meet.Graph.magnetic] at hs
  rw [hs,hp]
  rfl

theorem charge (hb : 1 ≤ B) :
    1 ≤ (w.slot U B).cost ∧ Meet.Graph.Charge (w.slot U B) (8*B) (w.panel.legs.card+1) := by
  have hc : 1 ≤ 2*(2*B) := by linarith
  have ht := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
    (one_le_pow₀ hc (n := w.panel.legs.card+1))
  refine ⟨ht,Nat.succ_pos _,zero_le_one.trans ht,?_⟩
  change 2 * (2*(2*B)) ^ (w.panel.legs.card+1) ≤ _
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.succ_ne_zero w.panel.legs.card)) (pow_nonneg (zero_le_one.trans hc) _)).trans_eq ?_
  rw [← mul_pow]
  rw [show (2:ℝ) * (2*(2*B)) = 8*B by ring]

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
