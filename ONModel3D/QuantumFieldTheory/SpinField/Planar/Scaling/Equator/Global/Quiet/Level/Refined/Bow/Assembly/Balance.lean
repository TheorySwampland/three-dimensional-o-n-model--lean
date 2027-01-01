module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Low
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recover the missing upper bound for a short wing. The
defects on the two opposite short wings add to a signed sum for
pairs whose reference circles have distant contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Set
open Clip (Region Low)

theorem comm (F : Set ℂ → ℝ) (A B : Set ℂ) : defect F A B = defect F B A := by
  rw [defect,defect,add_comm (F A),union_comm,inter_comm]

theorem balance (F : Set ℂ → ℝ) (A B D : Set ℂ) :
    defect F B (A ∪ D) + defect F (A ∩ D) B =
      defect F (B ∪ D) (A ∪ B) + defect F (B ∩ D) (A ∩ B) +
      defect F B A + defect F D B - defect F D A := by
  have h₁ : (B ∪ D) ∪ (A ∪ B) = B ∪ (A ∪ D) := by ext; simp only [mem_union]; tauto
  have h₂ : (B ∪ D) ∩ (A ∪ B) = (A ∩ D) ∪ B := by
    ext; simp only [mem_union,mem_inter_iff]; tauto
  have h₃ : (B ∩ D) ∪ (A ∩ B) = B ∩ (A ∪ D) := by
    ext; simp only [mem_union,mem_inter_iff]; tauto
  have h₄ : (B ∩ D) ∩ (A ∩ B) = (A ∩ D) ∩ B := by ext; simp only [mem_inter_iff]; tauto
  rw [comm F B A,comm F D B,comm F D A]
  unfold defect
  rw [h₁,h₂,h₃,h₄]
  ring

variable {T : ℝ} {F : Readout} {A B D : Region}

theorem recover (hT : 0 ≤ T)
    (hp : Low T (Clip.expense F B (fun z => A z ∪ D z)))
    (hm : Low T (Clip.expense F (fun z => A z ∩ D z) B))
    (hu : Bounds T (Clip.expense F (fun z => B z ∪ D z) (fun z => A z ∪ B z)))
    (hi : Bounds T (Clip.expense F (fun z => B z ∩ D z) (fun z => A z ∩ B z)))
    (ha : Bounds T (Clip.expense F B A)) (hd : Bounds T (Clip.expense F D B))
    (hb : Bounds T (Clip.expense F D A)) :
    Bounds (8*T) (Clip.expense F B (fun z => A z ∪ D z)) := by
  have hh := (((hu.add hi).add ha).add hd).sub hb
  exact (hp.recover hm hh fun z _ => balance (F z) (A z) (B z) (D z)).weaken (by linarith only [hT])

theorem commute (h : Bounds T (Clip.expense F A B)) : Bounds T (Clip.expense F B A) :=
  h.congr fun z _ => comm (F z) _ _

theorem same (he : ∀ z, A z = B z) (hT : 0 ≤ T) : Bounds T (Clip.expense F A B) := by
  refine (Bounds.zero _ fun z _ => ?_).weaken hT
  simp only [Clip.expense,defect,he,union_self,inter_self]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
