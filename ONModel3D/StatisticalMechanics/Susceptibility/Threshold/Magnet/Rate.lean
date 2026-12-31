module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet.Channel
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Compare at the outer wall radius itself. Wiring the complement
of the box of radius n−1 gives a score at radius n, which is also
the radius used in the axial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet

open MeasureTheory QuantumFieldTheory.SpinField Planar Planar.Scaling
open Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Thermal.Dose.Transport (magnet magnet_pos)
open Thermal.Exclusion.Wall.Response.Vector (uniform_harmonic)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α C : ℝ} {r n : ℕ}

def Rate (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ r n : ℕ, 1 ≤ r → r < n →
    8 * Relay.harmonic β ν (box (n-1)) (box r) 1 ≤ C * Direction.weight ν false r n

private theorem ratio (a : Growth ν α C) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    magnet ν n / magnet ν r ≤ C * Direction.weight ν false r n := by
  have hc := a.constant_pos
  have ha : Real.sqrt (axial ν r) ≤ Real.sqrt C * magnet ν r := by
    rw [magnet, ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (a.density r hr).1
  have hb : magnet ν n ≤ Real.sqrt C * Real.sqrt (axial ν n) := by
    rw [magnet, ← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (a.density n hn).2
  simp only [Direction.weight, Bool.false_eq_true, ite_false, one_mul, ← mul_div_assoc]
  rw [div_le_div_iff₀ (magnet_pos a.free hr) (Real.sqrt_pos.mpr (axial_pos a.free _))]
  refine (mul_le_mul hb ha (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hc.le, mul_assoc]

theorem rate (hν : IsFreeBoundaryState betaChi ν) : ∃ C > (0:ℝ), Rate betaChi ν C := by
  have ht := Current.bounded_twist
  obtain ⟨α,C,a⟩ := growth_of_contact hν ht (Current.Twist.contact_bounds hν)
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Thermal.Length.Remote.peaks ht
  obtain ⟨B,hB,hb⟩ := uniform_harmonic hν ht hK.le hM (by omega : 1 ≤ l)
    (hp ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)
  have hc := a.constant_pos
  refine ⟨8*(B*C),by positivity,fun r n hr hn => ?_⟩
  have hs := Wired.tau_score (by omega : r ≤ n-1) (by omega : n-1+1 ≤ n) 0
  rw [Thermal.Bond.move_zero,Thermal.Bond.move_zero,Nat.sub_add_cancel (by omega)] at hs
  rw [Relay.harmonic_tau ν (Critical.Cut.box_subset (by omega)),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hs.trans (hb r n n hr hn.le)).trans
    (mul_le_mul_of_nonneg_left (ratio a hr (hr.trans hn.le)) hB.le)) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnet
end
