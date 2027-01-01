module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Away from zero both neighboring curvatures lie in a fixed
compact interval. Below the threshold use the common growing cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}
variable {M B T : ℝ} {d' : Data}

def threshold (D k : ℝ) := 2*(max (10^9) D)^k

theorem alternative (hk : 16 ≤ k) (hs : 0 < s) (hu : s ≤ 1) (hl : s/2 ≤ τ)
    (ht : τ ≤ s) (D : ℝ) :
    (∃ ℓ, Index s ℓ k ∧ D ≤ ℓ) ∨
      (s ∈ Icc (threshold D k)⁻¹ (threshold D k) ∧
       τ ∈ Icc (threshold D k)⁻¹ (threshold D k)) := by
  let A := max (10^9) D
  have ha : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 10^9).trans (le_max_left ..)
  have hp := one_pos.trans_le ha
  have hi : 0 < k := by linarith only [hk]
  have hv : 1 ≤ A^k := one_le_rpow ha hi.le
  rcases le_total (A^k) s⁻¹ with h|h
  · left
    have hh := rpow_le_rpow (rpow_nonneg hp.le _) h (inv_pos.mpr hi).le
    rw [← rpow_mul hp.le,mul_inv_cancel₀ hi.ne',rpow_one] at hh
    refine ⟨_,⟨(le_max_left ..).trans hh,hs,?_,hk⟩,(le_max_right ..).trans hh⟩
    rw [← rpow_mul (inv_pos.mpr hs).le,inv_mul_cancel₀ hi.ne',rpow_one]
  right
  have hv' : (threshold D k)⁻¹ ≤ s/2 := by
    have h₁ := mul_le_mul_of_nonneg_left h zero_le_two
    rw [← div_eq_mul_inv,← inv_div] at h₁
    exact inv_le_of_inv_le₀ (half_pos hs) h₁
  have hh : 1 ≤ threshold D k := by change 1 ≤ 2*A^k; linarith only [hv]
  exact ⟨⟨hv'.trans (half_le_self hs.le),hu.trans hh⟩,hv'.trans hl,ht.trans (hu.trans hh)⟩

theorem compact_estimate (hh : 1 ≤ H) (hc : 1 ≤ C) (hk : 1 ≤ K) :
    ∃ V > (0:ℝ), ∀ {d : Data} {ε a M : ℝ} {m},
      Access d C K ε a M m → 0 < ε → d.s ∈ Icc H⁻¹ H →
      |d.value / d.s| ≤ V*a^2 := by
  obtain ⟨U,hU,hu⟩ := Data.bound
  have hv := Raw.constant_pos hh hc hk
  have hH := zero_lt_one.trans_le hh
  refine ⟨U*Raw.constant H C K*H,by positivity,?_⟩
  intro d ε a M m e hp hs
  have ht := (hu e.valid hc hk hp e.ready).trans
    (mul_le_mul_of_nonneg_left (Raw.constant_bound hh hs hc hk a) hU.le)
  have hi := (inv_le_comm₀ e.valid.curve hH).mpr hs.1
  rw [abs_div,abs_of_pos e.valid.curve,div_eq_mul_inv]
  exact (mul_le_mul ht hi (inv_pos.mpr e.valid.curve).le (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
