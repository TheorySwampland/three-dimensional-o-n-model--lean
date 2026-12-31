module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Interchange an increasing panel and a fixed comparison radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}


theorem transfer {y : I → ℝ} {z : ℝ} {Y : ℕ → I → ℝ} {Z : ℕ → ℝ} {b : I → ℝ}
    {B c : ℝ} (hc : 0 < c)
    (hb : Tendsto b l (𝓝 B)) (hz : Tendsto Z atTop (𝓝 z))
    (h : ∀ᶠ M : ℕ in atTop, Tendsto (Y M) l (𝓝 (Z M)) ∧
      ∀ᶠ i in l, |y i - Y M i| ≤ b i * Real.exp (-(c*M))) :
    Tendsto y l (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : Tendsto (fun M : ℕ => B * Real.exp (-(c*M))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
    simpa only [Function.comp_def,mul_zero] using ht.const_mul B
  have hp : 0 < ε/3 := by positivity
  obtain ⟨M,⟨hm,h₀⟩,h₁,h₂⟩ := (h.and ((he.eventually (gt_mem_nhds hp)).and
    (Metric.tendsto_nhds.mp hz _ hp))).exists
  filter_upwards [h₀,(hb.mul_const (Real.exp (-(c*M)))).eventually (gt_mem_nhds h₁),
    Metric.tendsto_nhds.mp hm _ hp] with i hi hi' hi''
  rw [Real.dist_eq]
  rw [Real.dist_eq] at hi'' h₂
  linarith only [abs_sub_le (y i) (Y M i) z,abs_sub_le (Y M i) (Z M) z,
    hi.trans_lt hi',hi'',h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
