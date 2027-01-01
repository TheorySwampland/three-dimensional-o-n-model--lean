module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A continuous angular order on each annular circle is cut out by
two disks. At the final angle the entire outer disk is filled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric

variable {u r p q θ t δ : ℝ} {z : ℂ}

def sweep (t : ℝ) :=
  if t ≤ 0 then (∅ : Set ℂ) else if 2*π ≤ t then univ
  else if t ≤ π then entry ∩ exit t else entry ∪ exit t

def region (p q t : ℝ) := ball (0:ℂ) p ∪ (ball 0 q ∩ sweep t)

theorem sweep_open (t : ℝ) : IsOpen (sweep t) := by
  unfold sweep entry exit
  split
  · exact isOpen_empty
  split
  · exact isOpen_univ
  split
  · exact isOpen_ball.inter isOpen_ball
  exact isOpen_ball.union isOpen_ball

theorem opened (p q t : ℝ) : IsOpen (region p q t) :=
  isOpen_ball.union (isOpen_ball.inter (sweep_open _))

theorem inner (p q t : ℝ) : ball 0 p ⊆ region p q t := subset_union_left

theorem outer (h : p ≤ q) (t : ℝ) : region p q t ⊆ ball 0 q :=
  union_subset (ball_subset_ball h) inter_subset_left

theorem zero (p q : ℝ) : region p q 0 = ball 0 p := by simp [region,sweep]

theorem full (h : p ≤ q) : region p q (2*π) = ball 0 q := by
  rw [region,sweep,ite_eq_right (by linarith only [pi_pos]),ite_eq_left le_rfl,inter_univ,
    union_eq_self_of_subset_left (ball_subset_ball h)]

theorem sweep_iff (hr : 0 < r) (he : 2*r*sin δ = 1-r^2)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ioc (-δ) (2*π-δ))
    (hl : 2*δ < t) (hu : t < 2*π-2*δ) :
    r • point θ ∈ sweep t ↔ θ < t+δ := by
  rw [sweep,ite_eq_right (by linarith only [hl,hδ.1]),ite_eq_right (by linarith only [hu,hδ.1])]
  by_cases ht : t ≤ π
  · rw [ite_eq_left ht,mem_inter_iff,entry_iff hr he,start_iff hδ hθ,exit_iff hr he]
    constructor
    · intro h
      have hh := (sine_iff (x := θ-t) hδ (by linarith only [hθ.1,ht])
        (by linarith only [h.1,hl])).mp h.2
      linarith only [hh]
    intro h
    exact ⟨by linarith only [h,ht],sine_lt hδ (by linarith only [hθ.1,ht]) (by linarith only [h])⟩
  rw [ite_eq_right ht,mem_union,entry_iff hr he,start_iff hδ hθ,exit_iff hr he]
  by_cases hh : θ < π+δ
  · exact iff_of_true (.inl hh) (by linarith only [hh,ht])
  rw [or_iff_right hh,sine_iff hδ (by linarith only [hu,hh,hδ.1]) (by linarith only [hθ.2,ht])]
  constructor <;> intro h <;> linarith only [h]

theorem sweep_mem (hr : 0 < r) (he : 2*r*sin δ = 1-r^2)
    (hδ : δ ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ioc (-δ) (2*π-δ))
    (hl : 2*δ < t) (hu : t < 2*π-2*δ ∨ t = 2*π) :
    r • point θ ∈ sweep t ↔ θ < t+δ ∨ t = 2*π := by
  rcases hu with h|rfl
  · rw [sweep_iff hr he hδ hθ hl h,or_iff_left (by linarith only [h,hδ.1])]
  simp only [sweep,ite_eq_right (by linarith only [pi_pos] : ¬ 2*π ≤ 0),ite_eq_left le_rfl,mem_univ,
    or_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
