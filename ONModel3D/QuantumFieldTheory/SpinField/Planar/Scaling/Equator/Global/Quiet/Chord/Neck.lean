module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Join
import Mathlib.Tactic.Linarith

/-! The same tangent coordinates identify both signs of the
second wing up to the height where the tangent ray starts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {r b h : ℝ} {w : ℂ}

theorem disk_iff (hr : 0 < r) (w : ℂ) :
    piece r w ↔ w.re^2 < -w.im*(2*r+w.im) := by
  unfold piece
  rw [mul_neg_iff]
  have hk : ¬r < 0 := not_lt.mpr hr.le
  simp only [hr,hk,true_and,false_and,or_false]
  constructor <;> intro ht <;> linarith only [ht]

theorem outside_iff (hr : 0 < r) (w : ℂ) :
    piece (-r) w ↔ w.im*(2*r-w.im) < w.re^2 := by
  unfold piece
  rw [mul_neg_iff]
  have hk : ¬0 < -r := not_lt.mpr (neg_nonpos.mpr hr.le)
  simp only [hk,neg_neg_of_pos hr,true_and,false_and,false_or]
  constructor <;> intro ht <;> linarith only [ht]

theorem reach_square (hh : 0 ≤ h) (hu : h ≤ r) (ht : h ≤ r*tan (b/2)^2) :
    0 ≤ Shoulder.abscissa r b h ∧ Shoulder.abscissa r b h ^ 2 = h*(2*r-h) := by
  have hk : r ≤ 2*r-h := by linarith only [hu]
  rw [Shoulder.abscissa,Shoulder.reach,ite_eq_left
    (ht.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)))]
  exact ⟨sqrt_nonneg _,sq_sqrt (mul_nonneg hh (hh.trans (hu.trans hk)))⟩

theorem convex_piece (hr : 0 < r) (hu : |w.im| ≤ r) (ht : |w.im| ≤ r*tan (b/2)^2) :
    piece r w ↔ w.im < 0 ∧ |w.re| < Shoulder.abscissa r b (-w.im) := by
  rw [disk_iff hr]
  rcases lt_or_ge w.im 0 with h|h
  · rw [abs_of_neg h] at hu ht
    have he := reach_square (neg_pos.mpr h).le hu ht
    rw [and_iff_right h,(sq_lt_sq₀ (abs_nonneg _) he.1).symm,sq_abs,he.2,sub_neg_eq_add]
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h)
    (show 0 ≤ 2*r+w.im by positivity)
  exact iff_of_false (not_lt.mpr (hh.trans (sq_nonneg _))) (fun hl => h.not_gt hl.1)

theorem concave_piece (hr : 0 < r) (hu : |w.im| ≤ r) (ht : |w.im| ≤ r*tan (b/2)^2) :
    piece (-r) w ↔ w.im < 0 ∨ (0 ≤ w.im ∧ Shoulder.abscissa r b w.im < |w.re|) := by
  rw [outside_iff hr]
  rcases lt_or_ge w.im 0 with h|h
  · have hq := mul_neg_of_neg_of_pos h (by linarith only [hr,h] : 0 < 2*r-w.im)
    exact iff_of_true (hq.trans_le (sq_nonneg _)) (Or.inl h)
  rw [abs_of_nonneg h] at hu ht
  have he := reach_square h hu ht
  rw [or_iff_right h.not_gt,and_iff_right h,(sq_lt_sq₀ he.1 (abs_nonneg _)).symm,he.2,sq_abs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
