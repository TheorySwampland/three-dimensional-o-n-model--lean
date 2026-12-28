module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Visible
import Mathlib.Tactic.Ring

/-! # Summing all separated scalar readings in the strip

The inverse mesh in the local source exactly absorbs the
multiplicity bound. The constant is uniform in the stencil, the
number of sites in its support and the choice of hole radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

variable {T : Stencil} {N M j : ℕ}

theorem amount (h : Within T j M) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (w : Word) (z : Spacing → Spacing) (y : Site) (Y : Finset (Fin w.n → Site))
    {C : ℝ}
    (hp : |pair ν (T.scalar ν 1) (shifted y) (Magnetic.sample w z (mesh j) Y)| ≤
      C * prediction (T.scalar ν 1) N) :
    |weight T (mesh j) w y * read ν T z (mesh j) w 1 (shifted y) Y| ≤
      |factor w (mesh j) y| * (mesh j).val^3 *
        (((M:ℝ)+2)*C * prediction (source ν T j) N) := by
  have hm := mul_le_mul (h.count_bound y) hp (abs_nonneg _) (by positivity)
  have he := mul_le_mul_of_nonneg_left hm (mul_nonneg
    (abs_nonneg (factor w (mesh j) y)) (pow_nonneg (mesh j).property.le 3))
  rw [weight,Magnetic.read,abs_mul,abs_mul,abs_mul,abs_of_nonneg (count_nonneg ..),
    abs_of_nonneg (pow_nonneg (mesh j).property.le 3),price]
  refine Eq.trans_le ?_ (he.trans_eq ?_) <;> ring

theorem principal_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hc : ∀ i, HasCompactSupport ⇑(w.test i)) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ {T : Stencil}, Within T j M →
      ∀ {N : ℕ}, 0 < N → DependsOn (source ν T j) (box N : Set Site) →
      |principal ν T (probeUnit ν S p) (mesh j) w hc N| ≤ A * prediction (source ν T j) N := by
  obtain ⟨C,hC,h⟩ := Magnetic.uniform hν hS hp vanishing hc
  refine ⟨Magnetic.mass (M+1) * (((M:ℝ)+2)*C),
    mul_pos (mass_pos _) (by positivity),?_⟩
  have ha := vanishing
  unfold Vanishing at ha
  filter_upwards [h,ha.eventually_le_const one_pos] with j hj hb T ht N hN hs
  have hx : IsBoundedObservable (T.scalar ν 1) := .of_continuous (T.continuous_scalar ν 1)
  have hi := prediction_nonneg (source ν T j) N
  unfold principal
  calc
    _ ≤ ∑ y ∈ scope T, |factor w (mesh j) y| * (mesh j).val^3 *
          (((M:ℝ)+2)*C * prediction (source ν T j) N) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => ?_)
      exact amount ht ν w _ y _ (hj hN hx (scaled_support hs)
        (fun _ hy => far_away hc _ _ (shifted y) hy))
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_assoc (Magnetic.mass (M+1))]
      exact mul_le_mul_of_nonneg_right (ht.mass w hb) (by positivity)

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
