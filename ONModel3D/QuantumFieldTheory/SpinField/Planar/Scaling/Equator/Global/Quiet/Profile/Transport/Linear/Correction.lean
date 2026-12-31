module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common short-wall bound on the sum of the two Taylor
corrections, uniform in the position of the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}
open Rigid.Special.WallFilter
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law
variable {A α κ K D : ℝ} {k r : ℕ} {R : Finset Site}
    {F G : Site → Observable}

open Response.Root (residualWeights displacement displacement_le
  measurable_displacement smooth_quadratic smooth_remainder price_pos)
open Stokes (correctionArray velocity)
open scoped ContDiff
variable {j : ℕ}

private theorem residual_bounded (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (s : Scale n A h)
    {v : Point 2 → Point 2} {o : Point 2} (hK : 0 ≤ K) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h * depth A h)) K j) :
    IsBoundedObservable (Response.Root.residual ν W H k n h (depth A h) o v) := by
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
      ∀ {B : Stokes.Potential},
        Flux.Regular (Flux.field (velocity B)) K →
        let Y := (correctionArray ν W H k A B Flux.quadratic h n +
          correctionArray ν W H k A B Flux.remainder h n)
        Fee n Y (C * h^ε) := by
  obtain ⟨a,b,ha,hb,hg,hg'⟩ := free_gains hν
  have hC : 0 < 24*K := by positivity
  obtain ⟨C,h₁,hq⟩ := fee_gain hg (by positivity) ha
    (show 2+a+((1:ℕ):ℝ) = 3+a by norm_num; ring) hp hA (price_pos W hk 1 hC)
  obtain ⟨D,h₂,hr⟩ := fee_gain hg' (by positivity) hb
    (show 1+b+((2:ℕ):ℝ) = 3+b by norm_num; ring) hp hA (price_pos W hk 2 hC)
  refine ⟨min (a/2) (b/2),lt_min (half_pos ha) (half_pos hb),C+D,by positivity,?_⟩
  filter_upwards [hq,hr,scales hp hA] with n hq' hr' s h B hv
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
  have hq'' := hq' hx (Stokes.quadratic s hν W H hk hv)
  have hr'' := hr' hy (Stokes.remainder s hν W H hk hv)
  refine (hq''.add hr'').mono ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_left _ _)) h₁.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hu (min_le_right _ _)) h₂.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
