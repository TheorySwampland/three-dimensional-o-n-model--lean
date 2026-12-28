module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Movement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic

/-! The spare distance at step i pays for translating the inner
site. Later steps may therefore use the same axial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2))
    (ρ : ℝ) (R i : ℕ) (Z : ℝ) : Prop :=
  ∀ u v : Site, (2:ℝ)^i ≤ ‖u‖ → 8*(R:ℝ) + 64*(2:ℝ)^i ≤ ‖v‖ →
    fourPoint ν 0 0 u v ≤ Z * axial ν R * width ν ρ i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i R : ℕ}
    {v : Site} {ρ Z : ℝ}

theorem input (hν : Active ν) (hZ : 1 ≤ Z)
    (h : ∀ j < i, Estimate ν ρ R j Z) (hd : 8*(R:ℝ) + 64*(2:ℝ)^i ≤ ‖v‖)
    {S : Finset Site} (hs : ∀ x ∈ S, Inner i x) :
    Input ν ρ i v S (Z * axial ν R) := by
  have hp : 0 < (2:ℝ)^i := by positivity
  have hR : 0 ≤ (R:ℝ) := by positivity
  have ht : axial ν R ≤ Z * axial ν R := le_mul_of_one_le_left (hν.axial_nonneg _) hZ
  have hc (x) (hx : x ∈ S) : 8*(R:ℝ) + 63*(2:ℝ)^i ≤ ‖v-x‖ := by
    linarith only [hd,hp,(hs x hx).2,norm_le_norm_sub_add v x]
  have hj {j : ℕ} (hl : 64*2^j ≤ 2^i) : 64*(2:ℝ)^j ≤ 2^i := by exact_mod_cast hl
  refine ⟨(hν.axial_nonneg R).trans ht,?_,?_,?_,?_,?_,?_,?_⟩
  · intro he
    rw [← he,norm_zero] at hd
    linarith only [hd,hp,hR]
  · refine le_trans ?_ ht
    exact hν.magnetic_order.le_axis (v := R) (by linarith only [hd,hp,hR])
  · intro x hx
    refine le_trans ?_ ht
    exact hν.magnetic_order.le_axis (v := R) (by linarith only [hc x hx,hp,hR])
  · exact fun x hx => by rw [dist_zero_left]; exact (hs x hx).1
  · intro x hx
    rw [dist_eq_norm]
    linarith only [hp,hR,hc x hx]

  · intro j hl x hx t
    have ha := norm_le_norm_sub_add (Mirror.tip (2^j) t x) x
    rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two] at ha
    refine le_trans ?_ ht
    exact hν.magnetic_order.le_axis (v := R)
      (by linarith only [hd,hR,hp,ha,(hs x hx).2,hj hl,norm_le_norm_sub_add v (Mirror.tip (2^j) t x)])
  intro j hl x hx t
  have hji : j < i := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp
    (by linarith only [hj hl,show 0 < (2:ℝ)^j by positivity])
  rw [fourPoint_comm_right,Return.Label.center hν, mul_comm (width _ _ _)]
  have hv : (2:ℝ)^j ≤ ‖Mirror.tip (2^j) t x-x‖ := by
    rw [← dist_eq_norm,Mirror.tip_dist,Nat.cast_pow,Nat.cast_two]
  exact h j hji _ _ hv (by linarith only [hj hl,hp,hc x hx])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
end
