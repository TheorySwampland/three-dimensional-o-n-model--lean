module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Definition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The Fourier transform of a compact real profile at complex frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex
open scoped Topology

def value (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, (g x : ℂ) * Complex.exp (I * z * x)

theorem value_real (g : ℝ → ℝ) (x : ℝ) :
    value g x = Poisson.transform g x := rfl

theorem deriv {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    HasDerivAt (value g) (I * value (fun x => x*g x) z) z := by
  let F := fun (w : ℂ) (x : ℝ) => (g x : ℂ) * Complex.exp (I * w * x)
  let D := fun (w : ℂ) (x : ℝ) => I * ((↑(x*g x) : ℂ) * Complex.exp (I * w * x))
  have hF (w : ℂ) : Continuous (F w) := by unfold F; fun_prop
  have hD : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (F · x) (D w x) w := by
    convert ((((hasDerivAt_id' w).const_mul I).mul_const (x:ℂ)).cexp.const_mul (g x:ℂ)) using 1
    unfold D
    push_cast
    ring
  let S := Metric.closedBall z 1
  have hs : S ∈ 𝓝 z := Metric.closedBall_mem_nhds z one_pos
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hc.isCompact).exists_bound_of_continuousOn
    hD.continuousOn
  have hcs : HasCompactSupport (fun x => (g x:ℂ)) := hc.comp_left (g := Complex.ofReal) rfl
  rw [value,← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := (tsupport g).indicator (fun _ => C)) hs
    (.of_forall fun w => (hF w).aestronglyMeasurable)
    ((hF z).integrable_of_hasCompactSupport hcs.mul_right)
    (show Continuous (D z) by unfold D; fun_prop).aestronglyMeasurable
    (.of_forall fun x w hw => ?_) (integrableOn_const hc.isCompact.measure_lt_top.ne
      |>.integrable_indicator (isClosed_tsupport g).measurableSet)
    (.of_forall fun x w _ => hd x w)).2
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx]
    exact hC (w,x) ⟨hw,hx⟩
  simp [D,image_eq_zero_of_notMem_tsupport hx,Set.indicator_of_notMem hx]

theorem continuous {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (value g) := continuous_iff_continuousAt.mpr fun z =>
  (deriv hg hc z).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
