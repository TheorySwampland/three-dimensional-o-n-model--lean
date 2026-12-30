module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Initial
import Mathlib.Tactic.Linarith

/-! Both Taylor corrections are bounded observables. Their different
mirror gains give a common positive power in the wall prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open QFTInfra.LatticeMaximalCorrelation (shift)
open Filter
open Selection.Network.Eliminate.Origin.Cap.Law
open Response.Local (cost width WallGain gain_cost)
open Stokes (reportBox)
open Score (assemble assemble_price)
open Response.Root (Scale residual residualWeights displacement displacement_le
  measurable_displacement smooth_quadratic smooth_remainder price_pos)
open Stokes (correctionArray velocity)
open scoped ContDiff

variable {ν : Grid.Law} {α κ A h K : ℝ} {n k j : ℕ}

private theorem residual_bounded (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (s : Scale n A h)
    {v : Point 2 → Point 2} {o : Point 2} (hK : 0 ≤ K) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h * depth A h)) K j) :
    IsBoundedObservable (residual ν W H k n h (depth A h) o v) := by
  let P := Grid.Net.plan W ν H k (n*h) (depth A h)
  let V := residualWeights P (displacement H n) h o v
  have hp := Grid.Net.valid_plan W H hν hk s.length s.depth
  have hB : 1 ≤ max 2 (Grid.Net.variancePrice W k) :=
    (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)
  have hw (t : P.Ω) : Response.Root.Bounded (P.data t) (depth A h)
      (50000 * K * 2 ^ (j+3) * (h * depth A h)^j) (V t) :=
    Response.Root.correction_bound (hp.regular t).center s.spacing s.depth
      (displacement_le H s.positive s.length t) hK hb
  have hm : ∀ m i b, Measurable fun t => V t m i b :=
    Response.Root.measurable_correction hp.measurable (measurable_displacement H n) hv h o
  have hh := s.spacing
  have hM := s.depth
  exact (Score.bounded_raw (V := V) hp (Signal.rate_pos _) hB hM
    (by positivity) hw hm (n*h) ((k:ℝ)^3)).smul ((n:ℝ)^3)

theorem corrections (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      ∀ {r : ℕ} {B : Stokes.Potential}, 16*n ≤ r →
        Flux.Regular (Flux.field (velocity B)) K →
        let Y := assemble n (correctionArray ν W H k A B Flux.quadratic h n +
          correctionArray ν W H k A B Flux.remainder h n)
        IsBoundedObservable Y ∧ prediction Y r ≤ C * h^ε := by
  obtain ⟨a,b,ha,hb,hg,hg'⟩ := free_gains hν
  have hC : 0 < 24*K := by positivity
  obtain ⟨C,h₁,hq⟩ := assemble_gain hg (by positivity) ha
    (show 2+a+((1:ℕ):ℝ) = 3+a by norm_num; ring) hp hA (price_pos W hk 1 hC)
  obtain ⟨D,h₂,hr⟩ := assemble_gain hg' (by positivity) hb
    (show 1+b+((2:ℕ):ℝ) = 3+b by norm_num; ring) hp hA (price_pos W hk 2 hC)
  refine ⟨min (a/2) (b/2),lt_min (half_pos ha) (half_pos hb),C+D,by positivity,?_⟩
  filter_upwards [hq,hr,scales hp hA] with n hq' hr' s h r B hw hv
  let X := correctionArray ν W H k A B Flux.quadratic h n
  let Y := correctionArray ν W H k A B Flux.remainder h n
  have hh : 0 < h := s.spacing
  have hu : h ≤ 1 := reportScale_le_one ..
  have hM : 1 ≤ depth A h := s.depth
  have hx (x) : IsBoundedObservable (X x) :=
    residual_bounded hν W H hk s hC.le (smooth_quadratic _ _)
      (hv.quadratic_bound _ (by positivity))
  have hy (x) : IsBoundedObservable (Y x) :=
    residual_bounded hν W H hk s hC.le (smooth_remainder hv.smooth _)
      (hv.remainder_bound _ (by positivity))
  have hq'' := hq' hw hx (Stokes.quadratic s hν W H hk hv)
  have hr'' := hr' hw hy (Stokes.remainder s hν W H hk hv)
  have hx' := Score.assemble_bounded hx n
  have hy' := Score.assemble_bounded hy n
  dsimp only
  rw [Score.assemble_add,add_mul]
  refine ⟨hx'.add hy',(prediction_add_le hx' hy' r).trans (add_le_add (hq''.trans ?_)
    (hr''.trans ?_))⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_left _ _)) h₁.le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_right _ _)) h₂.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
