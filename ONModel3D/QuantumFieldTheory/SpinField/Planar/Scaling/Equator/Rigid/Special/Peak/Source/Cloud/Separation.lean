module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scalar holes have fixed positive radii. Every external
magnetic wall is scaled independently and stays away from the
fixed holes and all other magnetic walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

variable {m n : ℕ} {δ : ℝ} {z : Config 2 m} {x : Config 2 n}

def walls (δ : ℝ) (x : Config 2 n) (m : ℕ) : Fin (m+n) → ℝ :=
  Fin.append (fun _ : Fin m => δ / 128) (fun i => δ / 128 * near x i)

structure Apart (δ : ℝ) (z : Config 2 m) (x : Config 2 n) : Prop where
  size : δ ∈ Ioc (0 : ℝ) 1
  fixed : Pairwise fun i j => δ ≤ dist (z i) (z j)
  free : Function.Injective x
  outside : ∀ i j, δ ≤ dist (z i) (x j)

namespace Apart

variable (h : Apart δ z x)
include h

theorem range (i : Fin (m+n)) : walls δ x m i ∈ Ioc (0 : ℝ) 1 := by
  have ha : δ / 128 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [h.size.1], by linarith only [h.size.2]⟩
  unfold walls
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact ha
  intro j
  rw [Fin.append_right]
  exact ⟨mul_pos ha.1 (near_pos h.free j),
    (mul_le_of_le_one_right ha.1.le (near_le x j)).trans ha.2⟩

theorem between (i : Fin m) (j : Fin n) :
    10 * (δ / 128 + δ / 128 * near x j) < dist (z i) (x j) := by
  have hd := h.size.1
  have hb := mul_le_of_le_one_right (by positivity : 0 ≤ δ/128) (near_le x j)
  linarith only [hd, hb, h.outside i j]

theorem split :
    Pairwise (fun i j => 10 * (walls δ x m i + walls δ x m j) <
      dist (Fin.append z x i) (Fin.append z x j)) := by
  intro i j
  unfold walls
  refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b hab
  · have he : a ≠ b := fun he => hab (congrArg _ he)
    simp only [Fin.append_left]
    linarith only [h.fixed he, h.size.1]
  · simp only [Fin.append_left, Fin.append_right]
    exact h.between a b
  · simp only [Fin.append_left, Fin.append_right]
    rw [add_comm, dist_comm]
    exact h.between b a
  have he : a ≠ b := fun he => hab (congrArg _ he)
  simp only [Fin.append_right]
  have hl (k) := mul_le_of_le_one_left (near_pos h.free k).le h.size.2
  linarith only [overlap h.free he, hl a, hl b]

end Apart


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
