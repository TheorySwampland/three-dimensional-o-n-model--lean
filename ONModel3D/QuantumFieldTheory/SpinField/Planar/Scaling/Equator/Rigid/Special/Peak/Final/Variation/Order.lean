module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Differential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A logarithmic derivative of any positive order convolves the level against
a mean-zero test. The constants here are independent of the chosen optical length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian MeasureTheory Filter Set Real
open Equator.Quiet.Profile (codim smooth smooth_zero smooth_contDiff smooth_deriv
  bump bump_smooth bump_compact bump_support)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ℝ → ℝ}

theorem optical_smooth (hν : IsFreeBoundaryState betaChi ν) : ContDiff ℝ ∞ (codim ν) :=
  contDiff_const.add ((smooth_contDiff hν (contDiff_infty_iff_deriv.mp bump_smooth).2
    bump_compact.deriv).div_const 2)

private theorem form (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ (a : ℝ) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ t : ℝ, 1 < |t| → g t = 0) ∧
      iteratedDeriv k (codim ν) = fun t => a + smooth ν (deriv g) t / 2 := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ⟨3,bump,bump_smooth,bump_compact,fun _ => bump_support,rfl⟩
  | succ k ih =>
    obtain ⟨a,g,hg,hc,hs,he⟩ := ih
    have hd := (contDiff_infty_iff_deriv.mp hg).2
    refine ⟨0,deriv g,hd,hc.deriv,fun t ht => ?_,?_⟩
    · have he : g =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with w hw
        exact hs w hw
      rw [he.deriv_eq,deriv_const]
    rw [iteratedDeriv_succ,he]
    funext t
    rw [zero_add]
    exact (((smooth_deriv hν hd hc.deriv t).div_const 2).const_add a).deriv

theorem order_bound (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ t, |iteratedDeriv k (codim ν) t| ≤ A := by
  obtain ⟨a,g,hg,hc,hs,he⟩ := form hν k
  have hd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hz : ∫ v, deriv g v = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v => (hg.differentiable (by simp) v).hasDerivAt)
      (hd.integrable_of_hasCompactSupport hc.deriv)
      (hg.continuous.integrable_of_hasCompactSupport hc)
  have ht (v : ℝ) (hv : 1 < |v|) : deriv g v = 0 := by
    have h : g =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw
      exact hs w hw
    rw [h.deriv_eq,deriv_const]
  obtain ⟨C,hC,h⟩ := smooth_zero hν
  refine ⟨max 1 (|a| + (C * ∫ v, |deriv g v|)/2),le_max_left ..,fun t => ?_⟩
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add le_rfl ?_).trans (le_max_right ..))
  rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h hd hc.deriv ht hz t) two_pos.le

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (A : ℝ) :=
  1 ≤ A ∧ ∀ k ≤ n, ∀ t, |iteratedDeriv k (codim ν) t| ≤ A

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    ∃ A, Uniform ν n A := by
  induction n with
  | zero =>
    obtain ⟨C,hC,h⟩ := order_bound hν 0
    exact ⟨C,hC,fun _ hk => (Nat.eq_zero_of_le_zero hk).symm ▸ h⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := order_bound hν (n+1)
    refine ⟨max A B,hA.trans (le_max_left ..),fun k hk t => ?_⟩
    rcases eq_or_lt_of_le hk with rfl|hl
    · exact (hb t).trans (le_max_right ..)
    exact (ha k (Nat.le_of_lt_succ hl) t).trans (le_max_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
