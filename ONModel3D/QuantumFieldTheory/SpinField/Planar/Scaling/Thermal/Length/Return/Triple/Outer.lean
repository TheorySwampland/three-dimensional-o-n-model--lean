module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! Outer distances in the two-scale exchange. The same constant is
valid for every pair of dyadic record radii, including the case of one
leg of arbitrary length above its auxiliary cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open Filter NonGaussian
open NonGaussian.Threshold (axial boxSum_pos twoPoint_nonneg)
open Critical (slidingConstant pointDecayConstant)

open StatisticalMechanics.PhaseDiagram

/-- Bounds for the ordinary and charge-two costs of the far mark.
The one-leg estimate uses the actual cutoff k of the other leg. -/
theorem outer_at (D₀ : ℝ) (ρ : Slope) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i : ℕ in atTop,
      ∀ (β : Band) (j : ℕ), Pair D₀ ρ C β i j →
        OuterAt ρ (XY.freeState β) j K := by
  obtain ⟨D,hD,hd⟩ := magnetic_lower_at ρ hC 8
  obtain ⟨Z,hZ,h⟩ := Ratio.control (ρ := ρ.val)
    (zero_le_one.trans ρ.property.1.le) (ρ.property.2.trans (by norm_num))
  obtain ⟨K,hK,h₁,h₂,h₃,h₄⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop pointDecayConstant).and
      ((eventually_ge_atTop (Z * slidingConstant * C)).and
        (eventually_ge_atTop (Z * slidingConstant)))))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi β j hp
  let ν := XY.freeState β
  have hν : Active ν := Active.band β
  have hj := hp.records
  have hsep := hp.separated
  have hm := hN j (by omega) hν
  have hctrl := h β β.property
  have hr : 0 < (2:ℕ)^j := by positivity
  have ha := (hν.A_pos hr).le
  have hb := (hν.amplitude_pos (2^j)).le
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy
    have hx : far (2^j) - y ∈ box (8*2^j) := by
      rw [Critical.mem_box_norm,← dist_eq_norm]
      simpa using hy.2
    rw [div_le_iff₀' (zero_lt_one.trans_le hK)]
    exact (hm hj.outer _ hx).trans
      (mul_le_mul_of_nonneg_right h₁ (hν.twoPoint_nonneg _))
  · intro y hy
    have hp := (Return.Label.magnetic hν (remote_far hy)).trans (Record.Axis.regular_upper hν.regular hr)
    exact hp.trans (mul_le_mul_of_nonneg_right h₂ ha)
  · intro y hy
    have hn : ∀ k, 0 ≤ Charge.axial ν k := fun _ => (hν.kernel_pos _).le
    rw [B,Qualification.amplitude,Real.sq_sqrt (hn _)]
    exact (Return.Label.charge hν (remote_far hy)).trans
      (le_mul_of_one_le_left (hn _) hK)
  · intro y z hy hz
    rw [H,Return.Label.center hν]
    exact (regular_pair hν hZ hctrl hj.charge (remote_norm hy) (remote_norm hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ ha) hb)
  · intro y hy k hk p hp
    rw [H,Bridge.fourPoint_comm_right,Return.Label.center hν]
    have hn : (↑(2^j:ℕ):ℝ) ≤ ‖far (2^j)-y‖ := by
      rw [norm_sub_rev]
      exact remote_norm hy
    have hw : (2:ℝ)^k ≤ ‖far (2^j)-y‖ :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by simpa using hn)
    rw [dist_eq_norm] at hp
    refine (hctrl k _ _ hp hw).trans (mul_le_mul_of_nonneg_right ?_ (hν.width_pos _ _).le)
    refine (mul_le_mul_of_nonneg_left (outer_density hν hr hn)
      (zero_le_one.trans hZ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₄ ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
