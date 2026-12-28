module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Field
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Pin a second wall by increasing a separate field. The original
finite field on the inner set is retained throughout the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open MeasureTheory Filter
open StatisticalMechanics hiding field
open PhaseDiagram
open LayerBridge.Twist (pinned pinned_pos scale_pos fixAngles cut)
open FixedCenter.Large.Plane (charge charge_edge charge_site)
open Thermal.Ring.Patch (field fixed magnet)
open Thermal.Length.Weak (tilt tilt_eq tilt_continuous tilt_pos)
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S W : Finset V) {t : ℝ}

def mixed (t u : ℝ) (p : XY.Charge V) : ℝ :=
  XY.fourier (charge g.left g.right) (Sum.elim g.coupling (field S t + field W u)) p

def score (t : ℝ) (p : XY.Charge V) : ℝ :=
  pinned W (fun z => XY.re (p z) * tilt g S t z) 1 / pinned W (tilt g S t) 1

theorem score_eq (t : ℝ) (p : XY.Charge V) :
    score g S W t p = XY.fourier (fun e => cut W (charge g.left g.right e))
      (Sum.elim g.coupling (field S t)) (cut W p) := rfl

private theorem plus (t u : ℝ) (z : V → Circle) :
    XY.angleWeight (charge g.left g.right) (Sum.elim g.coupling (field S t + field W u)) 1 z =
      tilt g S t z * LayerBridge.Twist.star W id u 1 z := by
  rw [tilt,XY.angleWeight,XY.angleWeight,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, charge_site, Pi.one_apply, mul_one, Pi.add_apply,
    add_mul, Finset.sum_add_distrib, ← add_assoc, LayerBridge.Twist.star, div_one,
    ← Real.exp_add]
  refine congrArg Real.exp (congrArg₂ (· + ·) rfl ?_)
  simp only [field,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← Finset.mul_sum]

theorem limit (t : ℝ) (p : XY.Charge V) :
    Tendsto (fun u => mixed g S W t u p) atTop (𝓝 (score g S W t p)) := by
  have hw := tilt_continuous g S t
  have hf := (XY.continuous_re.comp (map_continuous p)).fun_mul hw
  have hz := pinned_pos W hw (tilt_pos g S t) ((1 : V → Circle) ∘ id)
  refine ((LayerBridge.Twist.tendsto_star W id 1 hf).div
    (LayerBridge.Twist.tendsto_star W id 1 hw) hz.ne').congr' ?_
  filter_upwards with u
  simp only [mixed,XY.fourier,XY.coefficient,XY.partition,Pi.div_apply,
    div_div_div_cancel_right₀ (scale_pos W u).ne',plus,mul_assoc,Function.comp_apply]

omit [Fintype V] [Fintype E] in
theorem positive {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∀ e, 0 ≤ Sum.elim g.coupling (field S t + field W u) e := by
  rintro (e|i)
  · exact g.nonneg e
  exact add_nonneg (ite_nonneg ht le_rfl) (ite_nonneg hu le_rfl)

theorem score_nonneg (ht : 0 ≤ t) (p : XY.Charge V) : 0 ≤ score g S W t p := by
  apply ge_of_tendsto (limit g S W t p)
  filter_upwards [eventually_ge_atTop 0] with u hu
  exact XY.fourier_nonneg _ (positive g S W ht hu) _

theorem score_mono {U : Finset V} (ht : 0 ≤ t) (hw : W ⊆ U) (p : XY.Charge V) :
    score g S W t p ≤ score g S U t p := by
  apply le_of_tendsto_of_tendsto (limit g S W t p) (limit g S U t p)
  filter_upwards [eventually_ge_atTop 0] with u hu
  refine FixedCenter.Four.Word.fourier_mono _ (positive g S W ht hu)
    (B := Sum.elim g.coupling (field S t + field U u)) ?_ p
  rintro (e|i)
  · exact le_rfl
  refine add_le_add le_rfl ?_
  by_cases hi : i ∈ W
  · rw [field,field,ite_eq_left hi,ite_eq_left (hw hi)]
  rw [field,ite_eq_right hi]
  exact ite_nonneg hu le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
end
