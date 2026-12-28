module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Movement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic

/-! Keep a fixed axial price through the three reflections. The
price depends on a lower bound for the distance of each remote
image, including the reflected error term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)
open QFTInfra.LatticeMaximalCorrelation (Normal)

def debit (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i R : ℕ) :=
  8 * 32^ρ * axial ν R * width ν ρ i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D R : ℕ} {u v y : Site}

theorem price (hν : Active ν) (hD : 8 * (R:ℝ) ≤ D) {x : Site}
    (hx : (D:ℝ) ≤ 8*‖x‖) : twoPoint ν x ≤ axial ν R :=
  hν.magnetic_order.le_axis (v := R) (by linarith only [hD,hx])

theorem inward (hν : Active ν) (hi : 5 ≤ i)
    (hu : (2:ℝ)^i ≤ ‖u‖) (hy : Inner i y) (hv : (D:ℝ) ≤ 8*‖v‖) (hD : 8 * (R:ℝ) ≤ D) (ρ : ℝ) :
    fourPoint ν 0 0 u v ≤ debit ν ρ i R + fourPoint ν 0 0 v (-y) := by
  have hg : twoPoint ν u ≤ twoPoint ν (-y) := by
    rw [hν.twoPoint_neg]
    exact (hν.magnetic_order.le_axis (v := 2^i) (by simpa using hu)).trans
      (hν.magnetic_order.axis_le (NonGaussian.Threshold.Window.shell_natAbs (by simpa using hy.2)))
  have ht := local_estimate hν hi (by linarith [norm_nonneg u] : (2:ℝ)^i ≤ 8*‖u‖)
    (by rw [norm_neg]; exact hy.1 : (2:ℝ)^i ≤ 8*‖-y‖) ρ
  have hwidth := width_pos hν ρ i
  have hl := ht.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) (by positivity))
  have hp := hν.twoPoint_pos (-y)
  have htri : fourPoint ν 0 0 u v * twoPoint ν (-y) ≤
      fourPoint ν 0 0 u (-y) * twoPoint ν v + fourPoint ν 0 0 v (-y) * twoPoint ν u := by
    exact Return.Label.origin_triangle hν u v (-y)
  have hn : 0 ≤ fourPoint ν 0 0 v (-y) := by
    exact hν.H_nonneg _ _ _
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul]
  refine htri.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hg hn))
  exact (mul_le_mul hl (price hν hD hv) (hν.twoPoint_nonneg _)
    (by positivity)).trans_eq (by unfold debit; ring)

theorem outward (hν : Active ν) (hi : 5 ≤ i)
    (hD : 8 * (R:ℝ) ≤ D) (hd : 64*(2:ℝ)^i ≤ D) (ρ : ℝ) (n : Normal) (k : ℤ)
    (hl : (Charge.latticeFold n k).Lattice) (hv : (Charge.latticeFold n k).commonSide 0 v)
    (hx : (D:ℝ) ≤ 8*‖v‖) (hy : (D:ℝ) ≤ 8*‖n.mirror k (-y)‖) :
    fourPoint ν 0 0 (n.mirror k v) (-y) ≤ fourPoint ν 0 0 v (-y) + debit ν ρ i R := by
  obtain ⟨β,hβ,hfree⟩ : ∃ β : ℝ, 0 ≤ β ∧ IsFreeBoundaryState β ν := by
    obtain ⟨β,hb,rfl⟩ := hν
    exact ⟨β,hb.1.le,XY.freeState_free hb.1.le⟩
  have he := Charge.mirrorSum_le (Charge.latticeFold n k) hl hβ hfree
    (k := 2) (m := 1) (.inr rfl) (.inl rfl) hv none (some (-y))
  rw [mirrorSum_origin,mirrorSum_origin] at he
  change 2 * (fourPoint ν 0 0 (n.mirror k v) (-y) +
    fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y))) ≤
    2 * (fourPoint ν 0 0 v (-y) + fourPoint ν 0 0 v (n.mirror k (-y))) at he
  have hn : 0 ≤ fourPoint ν 0 0 (n.mirror k v) (n.mirror k (-y)) := by
    exact hν.H_nonneg _ _ _
  have hp := width_pos hν ρ i
  have ht : fourPoint ν 0 0 v (n.mirror k (-y)) ≤ debit ν ρ i R := by
    refine (local_estimate hν hi (by linarith [norm_nonneg v]) (by linarith [norm_nonneg (n.mirror k (-y))])
      ρ).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add (price hν hD hx)
      (price hν hD hy)) (by positivity)).trans_eq (by unfold debit; ring)
  linarith only [he,hn,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
end
