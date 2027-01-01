module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Partition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Verify the angular hypotheses for each marked interval,
including its two children and the final leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Real Set
open Bow.Contact (Target)

variable {h w : ℝ} {k j : ℕ}

def half (j : ℕ) := π/(2:ℝ)^j

theorem half_cases (j : ℕ) : half j ≤ π/2 ∨ half j = π := by
  cases j with
  | zero => right; simp [half]
  | succ j =>
    have hh : 2 ≤ (2:ℝ)^(j+1) := by
      rw [pow_succ]
      linarith only [show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)]
    exact .inl (div_le_div_of_nonneg_left pi_pos.le two_pos hh)

theorem half_high (j : ℕ) : half j ≤ π :=
  div_le_self pi_pos.le (one_le_pow₀ (by norm_num))

theorem Valid.angle (e : Valid h k j w) {u : ℝ}
    (hu : u ∈ Icc (half j/2) (half j)) (hh : u ≤ π/2 ∨ u = π) :
    Pattern u (scale h j) w (clearance j) (pitch h k) := by
  intro θ ht
  have hp : 0 < half j := by unfold half; positivity
  have ho := (half_pos hp).trans_le hu.1
  have hs := e.span.1
  have hl := tilt_bounds ht e.span e.depth
  change h/100 ≤ pitch h k θ ∧ pitch h k θ ≤ h at hl
  have hd : 0 < pitch h k θ := by linarith only [hl.1,hs]
  refine ⟨⟨ht,⟨hd,hl.2.trans e.span.2⟩,⟨ho,hu.2.trans (half_high _)⟩,?_,?_⟩,
    ?_,e.fits,hh,?_⟩
  · refine (mul_le_mul hl.2 hu.2 ho.le hs.le).trans ?_
    rw [half,scale]
    field_simp
    exact pi_lt_four.le
  · exact div_pos hs (by positivity)
  · refine le_trans ?_ (mul_le_mul hl.1 hu.1 (half_pos hp).le hd.le)
    rw [half,scale]
    field_simp
    linarith only [pi_gt_three]
  refine le_trans ?_ hu.1
  rw [clearance,half]
  field_simp
  linarith only [pi_gt_three]

theorem Valid.whole (e : Valid h k j w) :
    Pattern (half j) (scale h j) w (clearance j) (pitch h k) :=
  e.angle ⟨(half_lt_self (by unfold half; positivity)).le,le_rfl⟩ (half_cases j)

theorem Valid.child (e : Valid h k j w) :
    Pattern (half j/2) (scale h j) w (clearance j) (pitch h k) :=
  e.angle ⟨le_rfl,(half_lt_self (by unfold half; positivity)).le⟩
    (.inl (div_le_div_of_nonneg_right (half_high j) two_pos.le))

theorem bisect (j i : ℕ) :
    mark (j+1) (2*i+1) - half j = mark j i ∧
    mark (j+1) (2*i+1) + half j = mark j (i+1) := by
  have hl := width (2*i) (j+1)
  have hr := width (2*i+1) (j+1)
  rw [even,pow_succ] at hl
  rw [next,pow_succ] at hr
  have hp : 2*π/((2:ℝ)^j*2) = half j := by unfold half; ring
  exact ⟨by linarith only [hl,hp],by linarith only [hr,hp]⟩

theorem nodes (t : Target) : Nodes := by
  intro h k j w e _ i _
  have hg := e.whole.divide e.child t (mark (j+1) (2*i+1)) (half_cases j)
  rwa [(bisect j i).1,(bisect j i).2] at hg

theorem endpoints (t : Target) : Endpoints := by
  intro h k w e i _
  have hp : half k ≤ π/2 := by
    have hn : 2 ≤ (2:ℝ)^k := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e.depth
    exact div_le_div_of_nonneg_left pi_pos.le two_pos hn
  have hh := e.whole.pair t (mark (k+1) (2*i+1)) hp
  rwa [(bisect k i).1,(bisect k i).2] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
