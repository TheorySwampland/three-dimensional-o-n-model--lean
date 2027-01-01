module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Band.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Interpolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control both affine coefficient changes from overlap values, summing the geometric losses once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

open Equator.Quiet.Profile (telescope)

def slopeCost (K : ℝ) := 16*K*2^80

theorem short (hK : 0 < K) (h : |a+b*base (n+1)| ≤ 2*K*error n)
    (ht : |a+b*(base (n+1)/2)| ≤ 2*K*error n) :
    |a| ≤ 16*K*error n ∧ |b| ≤ slopeCost K*drift n := by
  rw [abs_le] at h ht
  have hu := mul_nonneg hK.le (error_pos n).le
  constructor
  · rw [abs_le]
    constructor <;> linarith only [h.1,h.2,ht.1,ht.2,hu]
  apply le_of_mul_le_mul_right _ (base_pos (n+1))
  rw [← abs_of_pos (base_pos (n+1)),← abs_mul,abs_of_pos (base_pos (n+1))]
  have he : slopeCost K * drift n * base (n+1) = 16*K*error n := by
    rw [slopeCost,error_eq,step n]
    ring
  rw [he,abs_le]
  constructor <;> linarith only [h.1,h.2,ht.1,ht.2,hu]

theorem transition {a' b' : ℝ} (hK : 0 < K)
    (h : Fits f K n a b) (k : Fits f K (n+1) a' b') :
    |a'-a| ≤ 16*K*error n ∧ |b'-b| ≤ slopeCost K*drift n := by
  have hh (s : ℝ) (hs : s ∈ Icc (base (n+1)/2) (base (n+1))) :
      |a'-a+(b'-b)*s| ≤ 2*K*error n := by
    have hu := abs_le.mp (h s (overlap n hs).1)
    have hl := abs_le.mp ((k s (overlap n hs).2).trans
      (mul_le_mul_of_nonneg_left (show error (n+1) ≤ error n from decay 140 (Nat.le_succ n)) hK.le))
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hl.1,hl.2]
  exact short hK (hh _ (right_mem_Icc.mpr (half_le_self (base_pos _).le)))
    (hh _ (left_mem_Icc.mpr (half_le_self (base_pos _).le)))

theorem total {a b : ℕ → ℝ} (hK : 0 < K)
    (h : ∀ n ∈ Icc j m, Fits f K n (a n) (b n)) (hn : n ∈ Icc j m) :
    |a m - a n| ≤ 2*(16*K)*error n ∧ |b m - b n| ≤ 2*slopeCost K*drift n := by
  have hi (i : ℕ) (hl : j ≤ i) (hu : i < m) :=
    transition hK (h i ⟨hl,hu.le⟩) (h (i+1) ⟨Nat.le_succ_of_le hl,hu⟩)
  have hc : 0 < slopeCost K := by unfold slopeCost; positivity
  refine ⟨?_,?_⟩
  · rw [error,pow_mul]
    refine telescope (g := a) (n₀ := j) (n₁ := m) (by positivity) (by positivity)
      (by norm_num) ?_ hn.1 hn.2 le_rfl
    intro i h₁ h₂
    rw [← pow_mul]
    exact (hi i h₁ h₂).1
  rw [drift,pow_mul]
  refine telescope (g := b) (n₀ := j) (n₁ := m) hc.le (by positivity) (by norm_num) ?_ hn.1 hn.2 le_rfl
  intro i h₁ h₂
  rw [← pow_mul]
  exact (hi i h₁ h₂).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band
end
