module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Field
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Send the field strength to infinity at the covered endpoint and
each patch separately. Both the numerator and the partition function
are divided by the same Haar normalization before taking this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open FixedCenter.Large.Plane (charge charge_edge charge_site angleAverage_eq_mean re_point)
open LayerBridge.Twist (pinned pinned_pos scale scale_pos)
open scoped Topology

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype J]
  (g : Bridge.Graph V E) (x : V) (S : Finset V)

/-- Average of the real root coordinate with all spins on `S` fixed at one. -/
def fixed : ℝ :=
  pinned S (fun z => XY.re (z x) * XY.angleWeight g.charge g.coupling 1 z) 1 /
    pinned S (XY.angleWeight g.charge g.coupling 1) 1

private theorem factor (t : ℝ) (z : V → Circle) :
    XY.angleWeight (charge g.left g.right) (Sum.elim g.coupling (field S t)) 1 z =
      XY.angleWeight g.charge g.coupling 1 z * LayerBridge.Twist.star S id t 1 z := by
  rw [XY.angleWeight, Fintype.sum_sum_type, Real.exp_add]
  simp only [XY.angleWeight, LayerBridge.Twist.star, Sum.elim_inl, Sum.elim_inr,
    charge_edge, charge_site, Pi.one_apply, mul_one, div_one, field, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rfl

private theorem angle_magnet (t : ℝ) :
    magnet g x S t =
      XY.angleAverage (charge g.left g.right) (Sum.elim g.coupling (field S t)) 1
        (fun z => XY.re (z x)) := by
  rw [angleAverage_eq_mean]
  have he (σ : V → Spin 2) : XY.re (XY.points V σ x) = (σ x).val 0 := re_point _
  simp only [he]
  rfl

theorem tendsto_magnet : Tendsto (magnet g x S) atTop (𝓝 (fixed g x S)) := by
  have hw := XY.continuous_angleWeight g.charge g.coupling 1
  have hf : Continuous (fun z : V → Circle =>
      XY.re (z x) * XY.angleWeight g.charge g.coupling 1 z) :=
    (XY.continuous_re.comp (continuous_apply x)).mul hw
  have hp := pinned_pos S hw (fun _ => Real.exp_pos _) ((1 : V → Circle) ∘ id)
  refine ((LayerBridge.Twist.tendsto_star S id 1 hf).div
    (LayerBridge.Twist.tendsto_star S id 1 hw) hp.ne').congr' ?_
  filter_upwards with t
  rw [angle_magnet, XY.angleAverage, XY.partition]
  simp only [Pi.div_apply, div_div_div_cancel_right₀ (scale_pos S t).ne', factor, mul_assoc]

/-- Limits of the field comparison. Each patch gets its own partition
function, and vertices in overlapping patches may be counted repeatedly. -/
theorem fixed_split (F : J → Finset V) (hF : ∀ i, F i ⊆ S)
    (hc : ∀ y ∈ S, ∃ i, y ∈ F i) :
    fixed g x S ≤ ∑ i, fixed g x (F i) := by
  refine le_of_tendsto_of_tendsto (tendsto_magnet g x S)
    (tendsto_finsetSum _ (fun i _ => tendsto_magnet g x (F i))) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact magnet_split g x S F hF hc ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
