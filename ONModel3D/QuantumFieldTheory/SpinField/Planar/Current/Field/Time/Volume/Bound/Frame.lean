module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.FreeLoss

/-! The same unnormalized panel row controls all three initial
charges as well as the moments of the complete clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open StatisticalMechanics.PhaseDiagram
open Twist.Row.Retain.Calm (Indexed domain Comparable)
open Bridge.Chain.Adaptive (Record axisStep padUnit)
open Relative.Probe (frame)
open Relative (duration)
open NearLeg (width)
open Threshold (free_at_chi)


abbrev model := XY.freeState betaChi
def cells (k : ℕ) : ℝ := ((2:ℝ)^k)^3

theorem cells_pos (k : ℕ) : 0 < cells k := by unfold cells; positivity

theorem card_window (k : ℕ) : ((window k).card : ℝ) ≤ 343 * cells k := by
  simpa only [cells, Nat.cast_pow, Nat.cast_two] using
    (Twist.Row.Jump.tile_size (show 1 ≤ 2^k from Nat.one_le_two_pow)).2

theorem unit_eq (k : ℕ) :
    unit (2^k) = cells k * Qualification.amplitude model (2^k) := by
  simp only [cells, unit, Nat.cast_pow, Nat.cast_two]

structure Ready (S : Arrival) (ρ A F : ℝ) (N k : ℕ) : Prop where
  nonneg : 0 ≤ S.q
  upper : S.q ≤ 1
  indexed : Indexed S
  inside : frame S.o k ⊆ domain S
  compare : Comparable model S k
  clean : ∀ x ∈ frame S.o k, S.q (S.P x) = 1
  origin : S.o = 0
  interior : ∃ δ, Twist.Row.Retain.Weak.Interior model
    (Twist.Row.Retain.Calm.state S S.q) (frame S.o k) δ
  record : Record model ρ A k
  moment : Moment.Bounds model ρ N F S k
  positive : 1 ≤ F

variable {S : Arrival} {ρ A F : ℝ} {N k : ℕ}

theorem row_nonneg (S : Arrival) (k : ℕ) : 0 ≤ S.row k :=
  Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..

namespace Ready
variable (h : Ready S ρ A F N k)
include h

theorem window_subset : window k ⊆ frame S.o k :=
  fun _ hx => (Chart.axis_frame h.origin (le_refl k) hx).1

theorem row_le : row S (window k) ≤ S.row k :=
  Chart.incoming h.indexed h.inside (f := id) (Set.injOn_id _) (fun _ hx => h.window_subset hx)

theorem duration_le_unit : duration model ρ k ≤ A * unit (2^k) := by
  rw [unit_eq, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (Long.Cone.Calm.record_units h.record).1 (cells_pos k).le

theorem squared_le :
    squared S (window k) S.a S.q ≤ F * (A * unit (2^k)) ^ 2 * S.row k :=
  h.moment.second.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Relative.duration_pos free_at_chi _ _).le
      h.duration_le_unit _) (zero_le_one.trans h.positive)) (row_nonneg S k))

end Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
