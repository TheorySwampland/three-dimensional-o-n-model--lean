module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Graph
import Mathlib.Tactic.Linarith

/-! Each cube face is the graph of a constant in its own frame.
A partial record on both walls uses twelve extra graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (Covered Graph cube_mono window)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open UniqueCFT.Entropy (cmi cmi_symm cmi_chain Submodular)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

theorem join (ha : Covered k 1 A) (hb : Covered l 1 B) : Covered (k+l) 1 (A ∪ B) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  refine ⟨Fin.append f g,fun x hx => ?_⟩
  rcases mem_union.mp hx with h | h
  · obtain ⟨i,hi⟩ := hf x h
    exact ⟨Fin.castAdd l i,by rw [Fin.append_left]; exact hi⟩
  obtain ⟨i,hi⟩ := hg x h
  exact ⟨Fin.natAdd k i,by rw [Fin.append_right]; exact hi⟩

def plane (i : Fin 3) (z : ℤ) : Graph 1 where
  frame := Matrix.of fun a j => if j = Equiv.swap 0 i a then 1 else 0
  orthogonal := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp
    by_cases h : a = b
    · subst b; simp
    · simp [h,Ne.symm h]
  height _ _ := z
  lipschitz u v u' v' := by rw [sub_self,abs_zero]; positivity

theorem on_plane (i : Fin 3) (x : Site) : (plane i (x i)).Near 1 x := by
  change |(∑ j, (if j = Equiv.swap 0 i 0 then 1 else 0 : ℝ) * (x j : ℝ)) - (x i : ℝ)| ≤ 1
  simp

def edge (o : Site) (n : ℕ) := move o (box (n+1)) \ move o (box n)

theorem covered (o : Site) (n : ℕ) : Covered 6 1 (edge o n) := by
  let F := fun i => plane i (o i + (n+1))
  let G := fun i => plane i (o i - (n+1))
  refine ⟨Fin.append F G,fun x hx => ?_⟩
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hx
  have h₁ := (dist_pi_le_iff (Nat.cast_nonneg _)).mp (in_cube.mp hu)
  have h₂ : ¬∀ i, dist (x i) (o i) ≤ (n:ℝ) := fun h =>
    hl (in_cube.mpr ((dist_pi_le_iff (Nat.cast_nonneg _)).mpr h))
  obtain ⟨i,hi⟩ := not_forall.mp h₂
  have hi' := h₁ i
  rw [Int.dist_eq] at hi hi'
  have h₃ : |x i - o i| ≤ ((n+1:ℕ):ℤ) := by exact_mod_cast hi'
  have h₄ : ¬ |x i - o i| ≤ (n:ℤ) := by exact_mod_cast hi
  rcases (show x i = o i + (n+1) ∨ x i = o i - (n+1) by
    rw [abs_le] at h₃ h₄
    omega) with he | he
  · refine ⟨Fin.castAdd 3 i,?_⟩
    rw [Fin.append_left]
    unfold F
    rw [← he]
    exact on_plane i x
  refine ⟨Fin.natAdd 3 i,?_⟩
  rw [Fin.append_right]
  unfold G
  rw [← he]
  exact on_plane i x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
