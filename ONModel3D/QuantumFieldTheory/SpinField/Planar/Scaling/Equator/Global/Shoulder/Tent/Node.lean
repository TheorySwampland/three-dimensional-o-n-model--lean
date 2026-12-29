module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic affine pieces indexed from the wall

The nodes approach the outer endpoint from below. Half-open ranges
cover the horizontal distances strictly smaller than the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent

open Set Filter
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

def scale (d : ℝ) (j : ℕ) := d / (2:ℝ)^j
def node (d : ℝ) (j : ℕ) := d - scale d j

def piece (f : ℝ → ℝ) (L d M x : ℝ) (j : ℕ) (σ : ℝ) :=
  Chord.line f L (scale d j) M (x+σ*node d j) (x+σ*node d (j+1))

@[simp] theorem scale_zero (d : ℝ) : scale d 0 = d := by simp [scale]

@[simp] theorem node_zero (d : ℝ) : node d 0 = 0 := by simp [node]

theorem scale_succ (d : ℝ) (j : ℕ) : scale d (j+1) = scale d j / 2 := by
  rw [scale,scale,pow_succ,div_div]

theorem node_step (d : ℝ) (j : ℕ) : node d (j+1) - node d j = scale d j/2 := by
  rw [node,node,scale_succ]
  ring

theorem scale_pos (hd : 0 < d) (j : ℕ) : 0 < scale d j := by unfold scale; positivity

theorem scale_strict (hd : 0 < d) : StrictAnti (scale d) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  rw [scale_succ]
  exact half_lt_self (scale_pos hd j)

theorem scale_le (hd : 0 < d) (j : ℕ) : scale d j ≤ d :=
  (scale_strict hd).antitone (Nat.zero_le j) |>.trans_eq (scale_zero d)

theorem node_strict (hd : 0 < d) : StrictMono (node d) :=
  fun _ _ h => sub_lt_sub_left (scale_strict hd h) d

theorem node_nonneg (hd : 0 < d) (j : ℕ) : 0 ≤ node d j :=
  sub_nonneg.mpr (scale_le hd j)

theorem node_lt (hd : 0 < d) (j : ℕ) : node d j < d :=
  sub_lt_self d (scale_pos hd j)

theorem tendsto_scale (d : ℝ) : Tendsto (scale d) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  unfold scale
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using ht.const_mul d

theorem tendsto_node (d : ℝ) : Tendsto (node d) atTop (𝓝 d) := by
  unfold node
  simpa only [sub_zero] using (tendsto_const_nhds (x := d)).sub (tendsto_scale d)

theorem locate (hu : 0 ≤ u) (hu' : u < d) :
    ∃ j : ℕ, u ∈ Ico (node d j) (node d (j+1)) := by
  have he : ∃ j, u < node d j := ((tendsto_node d).eventually (lt_mem_nhds hu')).exists
  have hh := Nat.find_spec he
  cases hj : Nat.find he with
  | zero => rw [hj,node_zero] at hh; exact (hu.not_gt hh).elim
  | succ j =>
    refine ⟨j,le_of_not_gt (Nat.find_min he ?_),hj ▸ hh⟩
    omega

theorem unique_node (hd : 0 < d)
    (hi : u ∈ Ico (node d i) (node d (i+1))) (hj : u ∈ Ico (node d j) (node d (j+1))) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge (((node_strict hd).monotone (Nat.succ_le_iff.mpr h)).trans hj.1)).elim
  · exact h
  exact (hj.2.not_ge (((node_strict hd).monotone (Nat.succ_le_iff.mpr h)).trans hi.1)).elim

theorem exists_piece (_hd : 0 < d) (hu : |u-x| < d) :
    ∃ (j : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      σ*(u-x) ∈ Ico (node d j) (node d (j+1)) := by
  obtain ⟨j,hj⟩ := locate (abs_nonneg _) hu
  rcases le_total 0 (u-x) with h|h
  · exact ⟨j,1,.inl rfl,by rwa [one_mul,← abs_of_nonneg h]⟩
  exact ⟨j,-1,.inr rfl,by rwa [neg_one_mul,← abs_of_nonpos h]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent
end
