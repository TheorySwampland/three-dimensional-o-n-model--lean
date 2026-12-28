module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Precision

/-! One enlargement suffices for the local comparisons. At fixed
scale the period threshold is uniform over centers, incoming sites
and choices of the exterior clocks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open Filter NonGaussian Twist.Row
open StatisticalMechanics.Susceptibility.Kernel (tendsto_side)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Bridge.Prediction (region region_mono)
open Relative.Probe (frame frame_outside)
open Retain.Calm (Indexed domain Comparable)

theorem comparison :
    ∃ L : ℕ, 16 ≤ L ∧ ∀ l ≥ L, ∀ k : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ P : Side in atTop,
      ∀ (o : Cube P) (q : Cube P → ℝ), Fresh (ball (l*2^k) o) q → ∀ y : Cube P,
        let S := arrival o q y
        Indexed S ∧ frame S.o k ⊆ domain S ∧ Comparable (freeState betaChi) S k ∧
          Retain.Weak.Interior (freeState betaChi) (Retain.Calm.state S q) (frame S.o k) δ ∧
          ∀ x ∈ frame S.o k, q (S.P x) = 1 := by
  obtain ⟨M, hM, hm⟩ := Retain.Periodic.interior
  have hL : 16 ≤ M*16 := by omega
  refine ⟨M*16, hL, ?_⟩
  intro l hl k δ hδ
  obtain ⟨d, hd, hc⟩ := Retain.Calm.comparable Threshold.free_at_chi k
  have he := lt_min hδ hd
  have hs : region 0 (M*(16*2^k)) ⊆ region 0 (l*2^k) :=
    region_mono _ (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hl)
  filter_upwards [tendsto_side.eventually (eventually_gt_atTop (2*(l*2^k))),
    hm M le_rfl (16*2^k) he] with P hp hi o q hq y
  have hu := (hi o 0 q hq.1 hq.2.1 (fun x hx => fresh hp hq x (hs hx))).restrict
    (frame_outside 0 k)
  obtain ⟨ha, hb⟩ := inside (hL.trans hl) hp hq y
  exact ⟨indexed o q y, ha, hc he (min_le_right ..) (arrival o q y) hu,
    hu.mono he (min_le_left ..), hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
