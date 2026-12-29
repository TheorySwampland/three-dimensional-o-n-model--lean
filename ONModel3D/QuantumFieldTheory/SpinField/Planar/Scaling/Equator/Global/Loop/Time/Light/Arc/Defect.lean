module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Comparison of the two boundary values at fixed positive radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology

variable {ι : Type*} {l : Filter ι} {f g : ι → ℂ → ℂ} {F G : ℂ → ℂ} {r d : ℝ}

structure Interior (l : Filter ι) (f : ι → ℂ → ℂ) (F : ℂ → ℂ) : Prop where
  entire : ∀ i, Differentiable ℂ (f i)
  continuous : ContinuousOn F {z | 0 ≤ z.im}
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ z : ℂ, 0 ≤ z.im → ‖f i z‖ ≤ C
  limit : ∀ K : Set ℂ, IsCompact K → K ⊆ {z | 0 < z.im} → TendstoUniformlyOn f F l K

def Defect (l : Filter ι) (f g : ι → ℂ → ℂ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ d → ‖f i x - g i (-(x:ℂ))‖ ≤ ε*|x|

theorem Defect.mass (h : Defect l f g d) (hf : ∀ i, Differentiable ℂ (f i))
    (hg : ∀ i, Differentiable ℂ (g i)) (hr : 0 < r) (hd : r ≤ d) :
    Tendsto (fun i => Arc.mass (f i) r + Arc.mass (g i) r - (2*π:ℂ)*f i 0) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/(2*r)/2 := by positivity
  filter_upwards [h _ he] with i hi
  rw [dist_zero_right]
  refine (mass_bound (hf i) (hg i) hr (ε := ε/(2*r)/2)
    (fun x hx => hi x (hx.trans hd))).trans_lt ?_
  rw [div_right_comm,div_mul_cancel₀ _ (by positivity : 2*r ≠ 0)]
  exact half_lt_self hε

theorem Defect.edge (h : Defect l f g d) (hf : ∀ i, Differentiable ℂ (f i))
    (hg : ∀ i, Differentiable ℂ (g i)) (hr : 0 < r) (hd : r ≤ d) :
    Tendsto (fun i => Arc.edge (f i) r - Arc.edge (g i) r) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/(2*r)/2/r := by positivity
  filter_upwards [h _ he] with i hi
  rw [dist_zero_right]
  refine (edge_bound (hf i) (hg i) hr he.le
    (fun x hx => hi x (hx.trans hd))).trans_lt ?_
  rw [div_mul_cancel₀ _ hr.ne',div_right_comm,div_mul_cancel₀ _ (by positivity : 2*r ≠ 0)]
  exact half_lt_self hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
