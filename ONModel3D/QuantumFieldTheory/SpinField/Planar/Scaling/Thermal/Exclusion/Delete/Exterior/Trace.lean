module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The interpolation disk is sampled at integer translations of
the lattice. The rounded step from a base point to a nearby point
has the prescribed limit. A local Schwarz bound then identifies the
holomorphic limit at the unrounded real argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Metric
open Stress.Fixed.Construction.Difference (chart_variation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_holomorphic_limit_of_norm_le)

variable {y t R M : ℝ} {P : ℝ → ι → ℝ} {f : ℝ → ℝ}

def offset (y t : ℝ) (n : ℕ) : ℤ := (⌊t * n⌋₊ : ℤ) - ⌊y * n⌋₊

def step (y t : ℝ) (n : ℕ) : ℝ := offset y t n * (n : ℝ)⁻¹

theorem step_limit (hn : Tendsto N l atTop) (hy : 0 < y) (ht : 0 < t) :
    Tendsto (fun j => step y t (N j)) l (𝓝 (t - y)) := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  refine (((tendsto_nat_floor_mul_div_atTop ht.le).comp hp).sub
    ((tendsto_nat_floor_mul_div_atTop hy.le).comp hp)).congr fun j => ?_
  simp [step,offset,sub_mul,div_eq_mul_inv]

def Chart (l : Filter ι) (N : ι → ℕ) (P : ℝ → ι → ℝ) (y R M : ℝ) : Prop :=
  ∀ᶠ j in l, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 R) ∧
    (∀ z ∈ ball 0 R, ‖H z‖ ≤ M) ∧
    ∀ t : ℝ, |step y t (N j)| < R → H (step y t (N j)) = P t j

theorem Chart.analytic [l.NeBot] (h : Chart l N P y R M) (hn : Tendsto N l atTop)
    (hy : 0 < y) (hr : 0 < R) (hm : 0 ≤ M)
    (hf : ∀ᶠ t in 𝓝 y, Tendsto (P t) l (𝓝 (f t))) : AnalyticAt ℝ f y := by
  classical
  let D (j : ι) (H : ℂ → ℂ) := DifferentiableOn ℂ H (ball 0 R) ∧
    (∀ z ∈ ball 0 R, ‖H z‖ ≤ M) ∧
    ∀ t : ℝ, |step y t (N j)| < R → H (step y t (N j)) = P t j
  let G (j : ι) := if hj : ∃ H, D j H then hj.choose else 0
  have hG (j : ι) : DifferentiableOn ℂ (G j) (ball 0 R) ∧
      ∀ z ∈ ball 0 R, ‖G j z‖ ≤ M := by
    unfold G
    split
    · rename_i hj
      exact ⟨hj.choose_spec.1,hj.choose_spec.2.1⟩
    · exact ⟨differentiableOn_const _,fun _ _ => by simpa using hm⟩
  obtain ⟨F,hF,_,hu⟩ := exists_holomorphic_limit_of_norm_le (l := l) (G := G)
    isOpen_ball hm (fun j => (hG j).1) (fun j => (hG j).2)
  have ha : AnalyticAt ℂ F ((y - y : ℝ) : ℂ) :=
    hF.analyticAt (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := (0:ℂ)) hr))
  have he : AnalyticAt ℝ (fun t : ℝ => (F ((t-y : ℝ) : ℂ)).re) y :=
    ha.re_ofReal.comp (f := fun t : ℝ => t - y) (analyticAt_id.sub analyticAt_const)
  apply he.congr
  filter_upwards [hf,eventually_gt_nhds hy,ball_mem_nhds y (half_pos hr)] with t ht ht' ht''
  let x : ℂ := ((t-y : ℝ) : ℂ)
  let w (j : ι) : ℂ := step y t (N j)
  have hw : Tendsto w l (𝓝 x) :=
    (Complex.continuous_ofReal.tendsto _).comp (step_limit hn hy ht')
  have hx : ‖x‖ < R / 2 := by
    rw [mem_ball,Real.dist_eq] at ht''
    simpa only [x,Complex.norm_real,Real.norm_eq_abs] using ht''
  have hx' := mem_ball_zero_iff.mpr (hx.trans (half_lt_self hr))
  have h₁ : Tendsto (fun j => G j (w j)) l (𝓝 (f t : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp ht).congr' ?_
    filter_upwards [h,hw.eventually (isOpen_ball.eventually_mem hx')] with j hj hj'
    have h₀ : ∃ H, D j H := hj
    have hs : |step y t (N j)| < R := by
      simpa only [w,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] using hj'
    unfold G
    rw [dite_eq_left h₀]
    exact (h₀.choose_spec.2.2 t hs).symm
  have h₂ : Tendsto (fun j => G j x) l (𝓝 (f t : ℂ)) := by
    apply h₁.congr_dist
    have hl := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul (2 * M / (R / 2))
    rw [mul_zero] at hl
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
    filter_upwards [Metric.tendsto_nhds.mp hw _ (half_pos hr)] with j hj
    exact chart_variation (hG j).1 (hG j).2 hx.le hj
  exact congrArg Complex.re (hu x hx' h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
