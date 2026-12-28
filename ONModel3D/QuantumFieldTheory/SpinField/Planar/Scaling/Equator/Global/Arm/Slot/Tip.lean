module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two missing tips and their exact information costs

The first contribution restores the remaining left wing against the
full right wing. The second restores the right wing against the
retained part of the left wing. Both use the original conditioning disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

def first (r v l : ℝ) := front r v \ left r v l
def last (r w l : ℝ) := back r w \ right r w l

theorem window_first (r v l : ℝ) : Sweep.Window (first r v l) :=
  (window_front ..).sdiff (window_left ..)

theorem window_last (r w l : ℝ) : Sweep.Window (last r w l) :=
  (window_back ..).sdiff (window_right ..)

theorem front_eq (r v l : ℝ) : left r v l ∪ first r v l = front r v := by
  have h : left r v l ⊆ front r v := inter_subset_left
  ext z
  exact ⟨fun hz => hz.elim (fun h' => h h') (fun h' => h'.1), fun hz =>
    (em (z ∈ left r v l)).elim Or.inl (fun h' => Or.inr ⟨hz,h'⟩)⟩

theorem back_eq (r w l : ℝ) : right r w l ∪ last r w l = back r w := by
  have h : right r w l ⊆ back r w := inter_subset_left
  ext z
  exact ⟨fun hz => hz.elim (fun h' => h h') (fun h' => h'.1), fun hz =>
    (em (z ∈ right r w l)).elim Or.inl (fun h' => Or.inr ⟨hz,h'⟩)⟩

def firstCost (S : Finset Sweep.Site → ℝ) (r v w l : ℝ) :=
  charge S (first r v l) (D r ∪ left r v l) (back r w)

def lastCost (S : Finset Sweep.Site → ℝ) (r v w l : ℝ) :=
  charge S (left r v l) (D r ∪ right r w l) (last r w l)

def clipped (S : Finset Sweep.Site → ℝ) (r v w l : ℝ) :=
  charge S (left r v l) (D r) (right r w l)

theorem first_nonneg (hs : Submodular S) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ firstCost S r v w l :=
  charge_nonneg hs (window_first ..) (window_back ..)
    ((apart_wings hr hv hw).mono_left sdiff_subset)

theorem last_nonneg (hs : Submodular S) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ lastCost S r v w l :=
  charge_nonneg hs (window_left ..) (window_last ..)
    ((apart_wings hr hv hw).mono inter_subset_left sdiff_subset)

theorem contact_split (S : Finset Sweep.Site → ℝ) (r v w l : ℝ) :
    contact S r (v*r) (w*r) - clipped S r v w l =
      firstCost S r v w l + lastCost S r v w l := by
  have hf := chain_left S (window_left r v l) (window_first r v l) (window_D r) (window_back r w)
  have hg := chain S (window_left r v l) (window_D r) (window_right r w l) (window_last r w l)
  rw [front_eq] at hf
  rw [back_eq] at hg
  change charge S (front r v) (D r) (back r w) - _ = _
  unfold clipped firstCost lastCost
  rw [hf,hg]
  ring

theorem first_geometry (hz : z ∈ first r v l) :
    |z.im| < r ∧ -(l*r) < z.re ∧ z.re ≤ -chord r z.im ∧
      -(v*r) - chord r z.im < z.re := by
  have ht : z ∈ tube r (-(v*r)) 0 := hz.1.1
  have he : ¬ z.re ≤ -(l*r) := fun he => hz.2 ⟨hz.1,he⟩
  refine ⟨ht.1,lt_of_not_ge he,le_of_not_gt ?_,ht.2.1⟩
  exact fun h => hz.1.2 ⟨ht.1,by simpa only [zero_sub] using h,ht.2.2⟩

theorem last_geometry (hz : z ∈ last r w l) :
    |z.im| < r ∧ z.re < l*r ∧ chord r z.im ≤ z.re ∧
      z.re < w*r + chord r z.im := by
  have ht : z ∈ tube r 0 (w*r) := hz.1.1
  have he : ¬ l*r ≤ z.re := fun he => hz.2 ⟨hz.1,he⟩
  refine ⟨ht.1,lt_of_not_ge he,le_of_not_gt ?_,ht.2.2⟩
  exact fun h => hz.1.2 ⟨ht.1,ht.2.1,by simpa only [zero_add] using h⟩

private theorem depth (hr : 0 < r) (hy : |z.im| < r) (hc : chord r z.im < l*r) :
    r - |z.im| < l^2 * r := by
  have hs : (chord r z.im)^2 = r^2 - z.im^2 := by
    rw [chord, Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hy.le.trans (le_abs_self r))))]
  have hm := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
  apply lt_of_mul_lt_mul_right _ hr.le
  rw [hs,mul_pow,← sq_abs z.im] at hm
  linarith only [hm,mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hy.le)]

theorem first_depth (hr : 0 < r) (hz : z ∈ first r v l) :
    r - |z.im| < l^2 * r := by
  obtain ⟨hy,hl,hc,_⟩ := first_geometry hz
  exact depth hr hy (by linarith)

theorem last_depth (hr : 0 < r) (hz : z ∈ last r w l) :
    r - |z.im| < l^2 * r := by
  obtain ⟨hy,hl,hc,_⟩ := last_geometry hz
  exact depth hr hy (hc.trans_lt hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end
