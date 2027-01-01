module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Gather
import Mathlib.Tactic.Positivity

/-! Uniform seed bounds and a single fixed update both
supply the required family of analytic germs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}


variable [CompleteSpace F]

theorem uniform (s : ι → Multi.Series E F) (hb : 0 < B)
    (h : ∀ i n, ‖(s i).terms n‖ ≤ B^n) : Nonempty (Cover (fun i => (s i).run)) := by
  refine ⟨⟨fun i => (s i).terms,B,1,hb,one_pos,fun i n => ?_,?_⟩⟩
  · rw [one_mul]
    exact h i n
  filter_upwards [(Multi.Series.gather s hb h).expansion.eventually_hasSum,
    Multi.Series.gather_run s hb h] with x hx he i
  rw [zero_add] at hx
  rw [← he i]
  exact hx.mapL (get (fun _ : ι => F) i)

omit [CompleteSpace F] in
theorem repeated (f : ℝ → E → F) (ha : AnalyticAt ℝ (Function.uncurry f) 0) (ι : Type) :
    Nonempty (Cover (fun _ : ι => f)) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hb := ENNReal.coe_pos.mp hr
  obtain ⟨C,hC,hh⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hb hr'
  refine ⟨⟨fun _ => p,(r:ℝ)⁻¹,C,by positivity,hC,fun _ n => ?_,?_⟩⟩
  · rw [inv_pow,← div_eq_mul_inv]
    exact hh n
  filter_upwards [hp.eventually_hasSum] with y hy _
  rw [zero_add] at hy
  exact hy

variable {f : ι → ℝ → E → F} (p : Cover f)

include p in
theorem partial_apply (i : ι) (hf : AnalyticAt ℝ (Function.uncurry (f i)) 0)
    (x : Sheet ι E) :
    fderiv ℝ (Function.uncurry (parallel f)) 0 (0,x) i =
      fderiv ℝ (Function.uncurry (f i)) 0 (0,x i) := by
  let ev := get (fun _ : ι => F) i
  have hh := ev.hasFDerivAt.comp 0 p.expansion.hasFDerivAt
  have hu := hf.differentiableAt.hasFDerivAt.comp_continuousLinearMap_of_eq
    (focus E i) (show focus E i 0 = 0 from map_zero _)
  have he : ev ∘ Function.uncurry (parallel f) =ᶠ[𝓝 0] Function.uncurry (f i) ∘ focus E i :=
    p.represents.mono fun _ hx => hx.2 i
  rw [p.expansion.fderiv_eq]
  exact DFunLike.congr_fun (hh.unique (hu.congr_of_eventuallyEq he)) (0,x)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
