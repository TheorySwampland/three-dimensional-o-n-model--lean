module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control a derivative and a quadratic remainder by a local size bound and a scaled series bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Finset
open scoped Topology

variable {h E K B t : ℝ} {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}

private theorem outer (hh : 0 < h) (hB : 0 ≤ B) (ht : h/2 ≤ |t|)
    (he : |f t| ≤ B) (hz : |f 0| ≤ B) (hd : |deriv f 0| ≤ B/h) :
    |f t-f 0-deriv f 0*t| ≤ 10*B/h^2*t^2 := by
  have hx : 1 ≤ 2*(|t|/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith only [ht]
  have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B*(|t|/h))
  have hy := mul_le_mul_of_nonneg_left hx hB
  have hw := mul_le_mul_of_nonneg_right hd (abs_nonneg t)
  rw [show B/h * |t| = B*(|t|/h) by ring] at hw
  have hq : 10*B/h^2*t^2 = 10*B*(|t|/h)^2 := by rw [div_pow,sq_abs]; ring
  rw [hq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith only [abs_sub (f t) (f 0),he,hz,hw,hx',hy]

theorem interpolation {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {h E K : ℝ} {f : ℝ → ℝ},
      0 < h → h ≤ 1/2 → 0 ≤ K → 0 ≤ E → Series K f →
      (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ E) →
      |deriv f 0| ≤ C*(E+K*h^n)/h ∧
      ∀ t : ℝ, |t| ≤ 1/2 → |f t-f 0-deriv f 0*t| ≤ C*(E+K*h^n)/h^2*t^2 := by
  obtain ⟨A,hA,ha⟩ := coefficients hn
  refine ⟨10*A,by linarith only [hA],?_⟩
  intro h E K f hh hl hK hE hs he
  obtain ⟨c,hc,ht⟩ := hs
  have hd := (derivative hK hc ht).deriv
  let B := A*(E+K*h^n)
  have hb : E ≤ B := (le_add_of_nonneg_right (by positivity : 0 ≤ K*h^n)).trans
    (le_mul_of_one_le_left (by positivity) hA)
  have hB := hE.trans hb
  have hu := ha hh hl hK hE hc ht he
  have hd' : |deriv f 0| ≤ B/h := by
    rw [hd,le_div_iff₀ hh]
    simpa only [pow_one,abs_mul,abs_of_pos hh] using hu 1
  rw [mul_assoc]
  refine ⟨hd'.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hB (by norm_num)) hh.le),?_⟩
  intro t ht'
  rcases le_total (h/2) |t| with hok|hok
  · exact outer hh hB hok ((he t ht').trans hb) ((he 0 (by norm_num)).trans hb) hd'
  have hr := remainder (f := f) hh hB hu (ht t (by linarith only [ht'])) hok 2
  rw [Finset.sum_range_succ,Finset.sum_range_one,pow_zero,mul_one,pow_one,
    div_pow,sq_abs] at hr
  rw [hd,at_zero ht,sub_sub]
  refine hr.trans ?_
  calc
    _ = 2*B/h^2*t^2 := by ring
    _ ≤ 10*B/h^2*t^2 := by gcongr; norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
