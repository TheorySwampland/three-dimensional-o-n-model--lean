module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Cutter
import Mathlib.Tactic.Linarith

/-! Both intermediate regions and the two final cuts have
at most sixteen supporting circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Metric Set Real
open Bow.Fan (RimSet)
open scoped Classical

variable {p q : ℂ} {a b w C : ℝ} {X Y R V : Set ℂ}

def trace (X Y R : Set ℂ) (p q : ℂ) (a b : ℝ) :=
  frontier X ∪ frontier Y ∪ frontier R ∪ circles (extra p q a b)

theorem card (p q : ℂ) (a b : ℝ) : (extra p q a b).card ≤ 4 := by
  rw [extra,Finset.card_product]
  apply Nat.mul_le_mul (show ({p,q} : Finset ℂ).card ≤ 2 from ?_)
    (show ({a,b} : Finset ℝ).card ≤ 2 from ?_)
  · simpa using Finset.card_insert_le p ({q} : Finset ℂ)
  simpa using Finset.card_insert_le a ({b} : Finset ℝ)

theorem rim (hh : 100 ≤ C) (h : Cutters w p q a b) (he : RimSet w X Y R)
    (ho : IsOpen V) (hv : frontier V ⊆ trace X Y R p q a b) :
    Terminal.Rim 16 C w V := by
  obtain ⟨K,hK,hf,hs,hd⟩ := he
  refine ⟨ho,K ∪ extra p q a b,
    (Finset.card_union_le ..).trans ((Nat.add_le_add hK (card p q a b))),?_,?_,?_⟩
  · intro x hx
    rcases hv hx with hn|hn
    · obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hf hn)
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inl hi),he⟩
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hn
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_union.mpr (.inr hi),he⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨hu,hl,hv⟩ := hs i hi
      exact ⟨by linarith only [hu,hh],by linarith only [h.cube,h.small.2,hl],
        by linarith only [hv],.inr (by linarith only [mul_le_mul hh hl (by norm_num) (by linarith only [hh])])⟩
    obtain ⟨hu,hl,hv⟩ := h.bounds hi
    exact ⟨by linarith only [hu,hh],h.cube.trans hl,by linarith only [hv,h.small.2],
      .inl (by linarith only [hv,mul_le_mul_of_nonneg_right hh h.small.1.le,h.small.1])⟩
  intro i hi j hj hn
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact hd i hi j hj hn
  · exact h.cube.trans (h.separate (hs i hi).2.1 hj)
  · rw [dist_comm]
    exact h.cube.trans (h.separate (hs j hj).2.1 hi)
  exact h.cube.trans (apart h.distance h.gap hi hj hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
