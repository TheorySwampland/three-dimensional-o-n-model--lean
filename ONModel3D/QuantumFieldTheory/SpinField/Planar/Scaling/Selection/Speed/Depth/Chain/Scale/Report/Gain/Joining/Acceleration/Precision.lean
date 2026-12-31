module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! It suffices to match a single fixed order of the finite
iterate. The exact weights need not be exponentially close on
the entire complex disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric Reference Reflect.Readout Translation
open Real (log exp)

namespace Approximation

variable {s K : ℝ}

theorem compare {v w : ℂ → ℂ} {a b : ℕ → ℂ → ℂ}
    (ha : Approximation s K v a) (hb : Approximation s K w b) (hs : 0 < s) {n k : ℕ}
    (he : jet (a n) k = jet (b n) k) :
    |jet v k - jet w k| ≤ 2*K/(s/2)^k * ((2:ℝ)^n)⁻¹ := by
  have hi := half_lt_self hs
  have hu : sphere (0:ℂ) (s/2) ⊆ ball 0 s :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hi)
  have hv := jet_distance ha.smooth (ha.stage n) (half_pos hs) hi
    (fun t ht => ha.error n t (hu ht)) k
  have hw := jet_distance hb.smooth (hb.stage n) (half_pos hs) hi
    (fun t ht => hb.error n t (hu ht)) k
  rw [← he,abs_sub_comm] at hw
  exact (abs_sub_le _ _ _).trans ((add_le_add hv hw).trans_eq (by ring))

private theorem fourth (m : ℕ) :
    ((2:ℝ)^(m/4))⁻¹ ≤ 2 * exp (-(log 2/4)*(m:ℝ)) := by
  have ha : (m:ℝ) ≤ 4*((m/4:ℕ):ℝ)+4 := by
    exact_mod_cast (by omega : m ≤ 4*(m/4)+4)
  have he := mul_le_mul_of_nonneg_right ha (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  have hf : ((2:ℝ)^(m/4))⁻¹ = exp (-(((m/4:ℕ):ℝ)*log 2)) := by
    rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [hf]
  conv_rhs =>
    lhs
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

theorem precision {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {v : A → ℂ → ℂ}
    (hs : 0 < s) (hK : 0 ≤ K)
    (h : ∀ k, ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ u,
      ∃ a b, Approximation s K ((T m).u x u) a ∧ Approximation s K (v u) b ∧
        jet (a (m/4)) k = jet (b (m/4)) k) :
    ∀ k, ∃ C > (0:ℝ), ∃ c > (0:ℝ),
      ∀ᶠ m : ℕ in atTop, ∀ n, 8*n ≤ m → ∀ x ∈ Translation.window n, ∀ u,
        |jet ((T m).u x u) k - jet (v u) k| ≤ C * exp (-c*m) := by
  intro k
  have hg := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*K/(s/2)^k * 2 + 1,by positivity,log 2 / 4,by positivity,?_⟩
  filter_upwards [h k] with m hm n hn x hx u
  obtain ⟨a,b,ha,hb,he⟩ := hm n hn x hx u
  refine (compare ha hb hs he).trans ((mul_le_mul_of_nonneg_left (fourth m)
    (by positivity : 0 ≤ 2*K/(s/2)^k)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
