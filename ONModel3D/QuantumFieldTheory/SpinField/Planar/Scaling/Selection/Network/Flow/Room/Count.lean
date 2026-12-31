module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Opening one active mark loses exactly one mark and changes the item count by at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

open Finset

theorem MarkAt.count (hm : MarkAt B s k i) (h : Ratio A B) :
    (if (s,i) ∈ lowSet then (lowItem B s i).marks else 0) +
    (if (s,i) ∈ highSet B then (highItem B h.base s i).marks else 0) + 1 = i.marks := by
  obtain ⟨t,n,rfl,hk,hs⟩ := hm
  simp only [low_mem_iff h hs,high_mem_iff h hs]
  simp only [lowItem,highItem,Sum.map_inr,ite_true,(cuts h hk hs).1,(cuts h hk hs).2,
    Item.marks,Sum.elim_inr]
  split_ifs <;> omega

namespace Cut

variable {a : Fin w.1} (h : Cut A B w s k a)

include h

theorem count :
    Flow.count (innerPart B s w).2 + Flow.count (outerPart B h.ratio.base s w).2 + 1 =
    Flow.count w.2 := by
  have hx (b : Fin w.1) :
      (if (s,w.2 b) ∈ lowSet then (lowItem B s (w.2 b)).marks else 0) +
      (if (s,w.2 b) ∈ highSet B then (highItem B h.ratio.base s (w.2 b)).marks else 0) +
      (if a = b then 1 else 0) = (w.2 b).marks := by
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      exact h.mark.count h.ratio
    rw [ite_eq_right hab]
    rcases h.mark.position h.ratio (h.legal (Ne.symm hab)) with hi|ho
    · obtain ⟨h₁,h₂⟩ := hi.mem h.ratio
      rw [ite_eq_left h₁,ite_eq_right h₂,hi.low h.ratio,add_zero,add_zero]
    obtain ⟨h₁,h₂⟩ := ho.mem h.ratio
    rw [ite_eq_right h₁,ite_eq_left h₂,ho.high h.ratio,zero_add,add_zero]
  have hu := sum_congr (s₁ := univ) rfl fun b _ => hx b
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at hu
  rw [Flow.count,Flow.count,Flow.count,innerPart,outerPart,each,each]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (sum_sift lowSet s w (fun i => (lowItem B s i).marks))
    (sum_sift (highSet B) s w (fun i => (highItem B h.ratio.base s i).marks))) rfl).trans hu

theorem sizes :
    w.1 ≤ (innerPart B s w).1 + (outerPart B h.ratio.base s w).1 + 1 ∧
    (innerPart B s w).1 + (outerPart B h.ratio.base s w).1 ≤ w.1+1 := by
  let c (b : Fin w.1) :=
    (if (s,w.2 b) ∈ lowSet then 1 else 0) + (if (s,w.2 b) ∈ highSet B then 1 else 0)
  let d (b : Fin w.1) := if a = b then 1 else 0
  have hx (b) : 1 ≤ c b + d b ∧ c b ≤ 1 + d b := by
    unfold c d
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      split_ifs <;> omega
    rw [ite_eq_right hab]
    rcases h.mark.position h.ratio (h.legal (Ne.symm hab)) with hi|ho
    · obtain ⟨h₁,h₂⟩ := hi.mem h.ratio
      rw [ite_eq_left h₁,ite_eq_right h₂]
      omega
    obtain ⟨h₁,h₂⟩ := ho.mem h.ratio
    rw [ite_eq_right h₁,ite_eq_left h₂]
    omega
  have he : ∑ i, c i = (innerPart B s w).1 + (outerPart B h.ratio.base s w).1 := by
    change ∑ i, c i = (sift lowSet s w).1 + (sift (highSet B) s w).1
    unfold c
    rw [sum_add_distrib,sift_card,sift_card]
  have hd : ∑ i, d i = 1 := by simp [d]
  have h₁ := sum_le_sum (s := univ) fun b _ => (hx b).1
  have h₂ := sum_le_sum (s := univ) fun b _ => (hx b).2
  simp only [sum_add_distrib,he,hd,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
