module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Invariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded microscopic menu reads the same small tilt for
all letters. Its weights stay in the right half-plane on a
smaller common disk and are positive on the real slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

namespace Family

variable (f : Family M C b D γ L s r curve start advance) (ℓ : U →L[ℂ] ℂ)

def tilt (m : ℕ → Bool) (t : ℂ) : ℂ := ℓ (f.v m t)

theorem tilt_zero (m : ℕ → Bool) : f.tilt ℓ m 0 = 0 := by
  rw [tilt,(f.zero m).1,map_zero]

theorem tilt_smooth [CompleteSpace U] (m : ℕ → Bool) :
    DifferentiableOn ℂ (f.tilt ℓ m) (ball 0 s) :=
  ℓ.differentiable.comp_differentiableOn (f.v_smooth m)

theorem tilt_real {P : AddSubgroup E} {Q : AddSubgroup U} {t : ℝ}
    (ht : (t:ℂ) ∈ ball (0:ℂ) s)
    (hp : Preserves (curve t) (start t) (advance t) P Q) (hQ : IsClosed (Q : Set U))
    (hℓ : ∀ u ∈ Q, (ℓ u).im = 0) (m : ℕ → Bool) : (f.tilt ℓ m t).im = 0 :=
  hℓ _ (f.v_mem ht hp hQ m)

theorem tilt_error {t : ℂ} (ht : t ∈ ball (0:ℂ) s) (m : ℕ) :
    ‖f.tilt ℓ (stop m) t - f.tilt ℓ full t‖ ≤
      2*‖ℓ‖*price C L*(1/2)^m := by
  rw [tilt,tilt,← map_sub]
  refine (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (f.v_error ht m) (norm_nonneg _)).trans_eq ?_)
  rw [div_pow,one_pow]
  ring

theorem menu {A : Type*} (read : A → U →L[ℂ] ℂ) {K : ℝ} (hK : ∀ a, ‖read a‖ ≤ K) :
    ∃ u > (0:ℝ), u ≤ s ∧ ∀ t ∈ ball (0:ℂ) u, ∀ m a,
      ‖f.tilt (read a) m t‖ ≤ 1/2 ∧ 1/2 ≤ (1 + f.tilt (read a) m t).re := by
  have hu : Tendsto (fun t : ℂ => K*(price C L*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℂ)).const_mul (price C L)).const_mul K
  obtain ⟨u,hu',hs⟩ := Metric.mem_nhds_iff.mp
    (hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2))
  refine ⟨min u s,lt_min hu' f.patch.positive,min_le_right _ _,fun t ht m a => ?_⟩
  have hv := f.v_le (ball_subset_ball (min_le_right u s) ht) m
  have hb : ‖f.tilt (read a) m t‖ ≤ 1/2 :=
    ((read a).le_opNorm _).trans ((mul_le_mul (hK a) hv (norm_nonneg _)
      ((norm_nonneg _).trans (hK a))).trans (hs (ball_subset_ball (min_le_left u s) ht)))
  refine ⟨hb,?_⟩
  rw [Complex.add_re,Complex.one_re]
  linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans hb)).1]

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
