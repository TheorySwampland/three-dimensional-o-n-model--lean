module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! At large price records, a single set of ordinary records supports
retention, up to an exceptional set of zero relative density. Applying
field removal at these records gives a subpower bound at every radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open StatisticalMechanics.PhaseDiagram.Threshold (Side)
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

variable {l : ℕ} {δ a α : ℝ}

theorem Sparse.prepared (hl : 4 ≤ l) (ha : 0 < a) (hδ : 12*a ≤ δ)
    (hα : 0 < α) (hα' : α < 1/8) :
    ∃ W : ℕ → Prop, Retain.Record.Prepared ν α W ∧
      Sparse.Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬W v} := by
  let ρ := 3-α/2
  have hρ : 3-α < ρ := by unfold ρ; linarith only [hα]
  have hr : ρ < 3 := by unfold ρ; linarith only [hα]
  have hc (H : ℝ) (hH : 0 < H) := Sparse.compared hl ha hδ hα hα' hH hρ hr
  have hq := Sparse.quiet_input ha hα (by linarith only [hρ,hα']) hr hc
  obtain ⟨_,hC,h⟩ := hc ((2:ℝ)^(1+α)) (by positivity)
  exact Retain.Record.prepare ha hα hC hq h

theorem subpower (hl : 4 ≤ l) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → price l s ≤ C * (s:ℝ)^δ := by
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have hd' : d ≤ 1 := min_le_right ..
  let α := d/16
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1/8 := by unfold α; linarith only [hd']
  have ha : 0 < d/12 := by positivity
  obtain ⟨W,hW,hr⟩ := Sparse.prepared hl ha (by linarith : 12*(d/12) ≤ d) hα hα'
  obtain ⟨C,hC,h⟩ := Removal.of_family hl hd' ha (by linarith only [hd']) hα
    (by unfold α; linarith only [hd]) (half_pos hα).le (half_lt_self hα) hr
    (hW.estimate hα hα' (half_pos hα) (by linarith only [hα']))
  exact ⟨C,hC,fun s hs => (h s hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hs) (min_le_left ..))
    (zero_le_one.trans hC))⟩

theorem uniform_subpower (hl : 4 ≤ l) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s →
      ∀ᶠ P : Side in atTop, Uniform P (C * (s:ℝ)^δ) l s := by
  obtain ⟨C,hC,h⟩ := subpower hl hδ
  refine ⟨C+1,by linarith,fun s hs => above_price (by omega) ((h s hs).trans_lt ?_)⟩
  have : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  exact mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
