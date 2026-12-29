module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Threshold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Geometry

/-! Use the largest coefficient degree to choose a common report
radius. The threshold for each individual degree is monotone in
that radius, so every coefficient is covered by the same report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {M q k p : ℕ} {K θ ρ : ℝ} {J H : List (Fin q)}
    {F G : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)}

open Band.Path (reportDivisor reportIndex report_far_window report_decay)
open Meet.Reading.Orbit.Insertion
open Meet.Reading

private theorem divisor_mono (m : ℕ) {d D : ℕ} (h : d ≤ D) :
    reportDivisor m d ≤ reportDivisor m D := by
  unfold reportDivisor
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) _)

private theorem threshold_mono (m K d : ℕ) {i j : ℕ} (h : i ≤ j) :
    threshold m K d i ≤ threshold m K d j := by
  unfold threshold Recovery.Layer.Band.Tree.combine Geometry.scale
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right h))) _

theorem common_window {d D n j₀ K₀ : ℕ} {y : Fin q → Site}
    (hK : 4*K ≤ (K₀:ℝ)) (hy : Placed m K n y) (hn : 0 < n)
    (hd : d ≤ D) (h : reportDivisor m D*(j₀+1) ≤ (width m)^n)
    (i pivot : Fin q) (hi : i ≠ pivot) :
    (threshold m K₀ d (reportIndex m m D n):ℝ) < ‖width m • (y i-y pivot)‖ := by
  have hh := divisor_mono m hd
  have hc : reportDivisor m d*(j₀+1) ≤ (width m)^n :=
    (Nat.mul_le_mul_right _ hh).trans h
  have hr : reportIndex m m D n ≤ reportIndex m m d n :=
    Nat.div_le_div_left hh (by unfold reportDivisor; positivity)
  exact lt_of_le_of_lt (Nat.cast_le.mpr (threshold_mono m K₀ d hr))
    ((report_far_window hK hy.radius (hy.gap hn) hc pivot (width_pos m)).2.1 i hi)

theorem common_decay (m : ℕ) (hw : 1 < (width m:ℝ)) (hθ : 0 < θ) :
    ∃ w : ℕ, ∀ D n : ℕ, (Orbit.weight w (reportIndex m m D n))⁻¹ ≤
      (reportDivisor m D:ℝ)^w * θ^n := by
  obtain ⟨w,hw'⟩ := exists_pow_lt_of_lt_one hθ (inv_lt_one_of_one_lt₀ hw)
  refine ⟨w,fun D n => (report_decay m m D n w (le_refl (w:ℝ))).trans ?_⟩
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast,← inv_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hw'.le _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
