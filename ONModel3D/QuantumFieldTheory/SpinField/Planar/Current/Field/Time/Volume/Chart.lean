module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window

/-! The periodic graph supplies the intact arrival chart and the
terminal row bound together. The enlargement is fixed before the
radius or the accuracy of the local readings is specified. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open Filter NonGaussian Twist.Row
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length (X)
open Relative.Probe (frame)
open Retain.Calm (Indexed domain Comparable)

theorem prepare {p C : ℝ} (hp : 1 ≤ p) (hC : 0 < C) :
    ∃ L : ℕ, 4 ≤ L ∧ ∀ l ≥ L, ∃ W > (0 : ℝ), ∀ k : ℕ,
      Charge.Regular (X betaChi) p C (2^k) → ∀ δ > (0 : ℝ), ∀ᶠ P : Side in atTop,
      ∀ (o : Cube P) (q : Cube P → ℝ), Fresh (ball (l*2^k) o) q → ∀ y : Cube P,
        let S := arrival o q y
        Indexed S ∧ frame S.o k ⊆ domain S ∧ Comparable (freeState betaChi) S k ∧
          Retain.Weak.Interior (freeState betaChi) (Retain.Calm.state S q) (frame S.o k) δ ∧
          (∀ x ∈ frame S.o k, q (S.P x) = 1) ∧
          S.row k ≤ W * ∑ x ∈ box (3*2^k), Bridge.response S.graph q y (S.P x) := by
  obtain ⟨L, hL, he⟩ := comparison
  obtain ⟨d, hd, hm⟩ := mean Threshold.free_at_chi hp hC
  refine ⟨L, by omega, fun l hl => ⟨d⁻¹, inv_pos.mpr hd, ?_⟩⟩
  intro k hr δ hδ
  filter_upwards [he l hl k δ hδ] with P H o q hq y
  obtain ⟨hi, hs, hc, hu, hf⟩ := H o q hq y
  exact ⟨hi, hs, hc, hu, hf, box_bound hd (hm k hr) hi hs (panel hi hc hu hf) rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
