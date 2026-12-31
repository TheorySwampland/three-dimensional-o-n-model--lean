module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Trim
import Mathlib.Tactic.Linarith

/-! Two sawtooth radii let both trimmed regions grow strictly on each radius interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set

variable {p q : ℂ} {X Y : Set ℂ} {C h : ℝ}

def slot (C h r : ℝ) : ℤ := ⌊4*(C+1)*r/h⌋

def residue (C h r : ℝ) := (C+1)*r - slot C h r*h/4

def deep (C h r : ℝ) := 3*h - residue C h r

def shallow (C h r : ℝ) := h + residue C h r

theorem limits (hh : 0 < h) (C r : ℝ) :
    shallow C h r ∈ Icc h (5*h/4) ∧ deep C h r ∈ Icc (11*h/4) (3*h) := by
  have hu : (slot C h r:ℝ)*h ≤ 4*(C+1)*r := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hv : 4*(C+1)*r < ((slot C h r:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  unfold shallow deep residue
  constructor <;> constructor <;> linarith only [hu,hv]

theorem radii (hh : 0 < h) (C r : ℝ) :
    h ≤ shallow C h r ∧ shallow C h r + h ≤ deep C h r ∧ deep C h r ≤ 3*h := by
  obtain ⟨h₁,h₂⟩ := limits hh C r
  exact ⟨h₁.1,by linarith only [hh,h₁.2,h₂.1],h₂.2⟩

variable {R S : Set ℂ} {r s : ℝ}

theorem trim_nested (hX : closure X ⊆ Y) (hR : closure R ⊆ S)
    (hp : dist p q ≤ C*|r-s|) (hs : r < s) (hw : slot C h r = slot C h s) :
    closure (trim R p (deep C h r) (shallow C h r) X) ⊆
      trim S q (deep C h s) (shallow C h s) Y := by
  rw [abs_of_neg (sub_neg.mpr hs)] at hp
  have h₁ : dist p q + deep C h s < deep C h r := by
    unfold deep residue
    rw [hw]
    linarith only [hp,hs]
  have h₂ : dist p q + shallow C h r < shallow C h s := by
    unfold shallow residue
    rw [hw]
    linarith only [hp,hs]

  rw [trim,closure_union,closure_union]
  rintro z ((hz|hz)|hz)
  · exact .inl (.inl ⟨hX (closure_mono inter_subset_left hz),
      hR (closure_mono inter_subset_right hz)⟩)
  · have he : deep C h r ≤ dist z p := by
      refine closure_minimal (t := {z | deep C h r ≤ dist z p}) ?_
        (isClosed_le continuous_const (continuous_id.dist continuous_const)) hz
      intro y hy
      exact (not_le.mp (mt mem_closedBall.mpr hy.2)).le
    refine .inl (.inr ⟨hX (closure_mono sdiff_subset hz),?_⟩)
    rw [mem_closedBall,not_le]
    linarith only [he,h₁,dist_triangle z q p,dist_comm p q]
  have he : z ∈ closedBall p (shallow C h r) :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hz
  refine .inr ⟨hR (closure_mono inter_subset_left hz),?_⟩
  rw [mem_ball]
  linarith only [mem_closedBall.mp he,h₂,dist_triangle z p q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
