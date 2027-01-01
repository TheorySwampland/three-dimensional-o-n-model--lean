module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Lattice
import Mathlib.Tactic.Linarith

/-! A single cap supplies a nested reference circle when the
other region is made from the two endpoint caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (belt widths)

variable {θ d t : ℝ} {k : ℝ → ℝ}

theorem moving_post (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b : ℝ) :
    Steady 20 (post θ d b) := by
  intro r hr s hs
  have h := Data.mk ht hd hr
  have g := Data.mk ht hd hs
  rcases lt_trichotomy r s with he|he|he
  · rw [abs_of_neg (sub_neg.mpr he),neg_sub]
    linarith only [he,h.travel g he b]
  · simp [he]
  rw [abs_of_pos (sub_pos.mpr he),dist_comm]
  linarith only [he,g.travel h he b]

theorem moving_size (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) :
    Steady 20 (size θ d) := by
  intro r hr s hs
  have h := Data.mk ht hd hr
  have g := Data.mk ht hd hs
  rw [Real.dist_eq]
  rcases lt_trichotomy r s with he|he|he
  · rw [abs_of_neg (sub_neg.mpr he),neg_sub]
    exact abs_le.mpr (by constructor <;>
      linarith only [he,(h.increase g he).1,(h.increase g he).2])
  · simp [he]
  rw [abs_of_pos (sub_pos.mpr he)]
  exact abs_le.mpr (by constructor <;>
    linarith only [he,(g.increase h he).1,(g.increase h he).2])

theorem notch_disk (θ d b t : ℝ) (k : ℝ → ℝ) (r : ℝ) (h : Data θ d r) :
    (notch θ d b t k).disk r = cap (θ,r) d b := (h.disk b).symm

theorem Crossing.guide (hk : Crossing θ d t k) (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000))
    (hu : t ∈ Ioc 0 (π/2)) (b : ℝ) :
    Guide (notch θ d b t k) := by
  have hr (v : ℝ) : Steady 20 (fun r => k r • unit v) := by
    intro r hr s hs
    rw [dist_line,← Real.dist_eq]
    exact hk.steady r hr s hs
  refine ⟨moving_post ht hd b,hr (b-t),hr (b+t),moving_size ht hd,?_,?_,?_,
    fun _ h => hk.start ⟨ht,hd,h⟩ b,fun _ h => hk.finish ⟨ht,hd,h⟩ b,
    fun _ h => hk.different h hu b⟩
  · intro r h₁ s h₂ he
    rw [notch_disk _ _ _ _ _ _ ⟨ht,hd,h₁⟩,notch_disk _ _ _ _ _ _ ⟨ht,hd,h₂⟩]
    exact (single ht hd b).nested _ h₁ _ h₂ he
  · intro r h₁
    have hh := Data.mk ht hd h₁
    change ‖post θ d b r‖ ≤ 1
    rw [hh.norm]
    linarith only [hh.offset_bounds.2]
  intro r h₁
  dsimp only [notch]
  have hh := (Data.mk ht hd h₁).range
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
