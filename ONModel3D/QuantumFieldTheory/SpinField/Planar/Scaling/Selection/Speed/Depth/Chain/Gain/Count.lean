module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Shell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The distance band of one cutoff step has cubic size. Summing the
inverse-square envelope over that band costs one further power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Equator.Window.Prediction (gap gap_le gap_symm gap_triangle)
open scoped Classical

def shell (m : ℕ) (i : Site) (n : ℕ) : Finset Site :=
  (box m).filter fun j => n < gap i j ∧ gap i j ≤ 2*(n+1)

theorem shell_count : ∃ C ≥ (1:ℝ), ∀ m i n,
    ((shell m i n).card : ℝ) ≤ C*((n:ℝ)+1)^3 ∧
    (∑ j ∈ shell m i n, ∑ k ∈ shell m i n, (((gap j k:ℝ)+1)^2)⁻¹) ≤ C*((n:ℝ)+1)^4 := by
  refine ⟨16250,by norm_num,?_⟩
  intro m i n
  let S := shell m i n
  have hgap {j : Site} (hj : j ∈ S) : gap i j ≤ 2*(n+1) :=
    (Finset.mem_filter.mp hj).2.2
  have hbox : S ⊆ StatisticalMechanics.move i (box (2*(n+1))) :=
    fun _ hj => gap_le.mp (hgap hj)
  have hcard : (S.card:ℝ) ≤ 125*((n:ℝ)+1)^3 := by
    calc
      _ ≤ ((StatisticalMechanics.move i (box (2*(n+1)))).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hbox)
      _ = (4*((n:ℝ)+1)+1)^3 := by
        rw [StatisticalMechanics.move,Finset.card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
        push_cast
        ring
      _ ≤ (5*((n:ℝ)+1))^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n]) 3
      _ = _ := by ring
  have hdiam {j k : Site} (hj : j ∈ S) (hk : k ∈ S) : gap j k ≤ 4*(n+1) := by
    have ht := gap_triangle j i k
    rw [gap_symm j i] at ht
    have hj' := hgap hj
    have hk' := hgap hk
    omega
  have hrow {j : Site} (hj : j ∈ S) :
      (∑ k ∈ S, (((gap j k:ℝ)+1)^2)⁻¹) ≤ 130*((n:ℝ)+1) := by
    have hs := Recovery.Layer.Match.near_sum S j (4*(n+1)) (a := 1) zero_le_one
    calc
      _ = ∑ k ∈ S, if gap j k ≤ 4*(n+1) then 1/(1+(gap j k:ℝ))^2 else 0 := by
        exact Finset.sum_congr rfl fun _ hk => by rw [ite_eq_left (hdiam hj hk),one_div,add_comm (1:ℝ)]
      _ ≤ 26*(1+((4*(n+1):ℕ):ℝ))*1 := hs
      _ ≤ _ := by
        push_cast
        linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hcard.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)),?_⟩
  calc
    _ ≤ ∑ j ∈ S, 130*((n:ℝ)+1) := Finset.sum_le_sum fun _ hj => hrow hj
    _ = (S.card:ℝ)*(130*((n:ℝ)+1)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (125*((n:ℝ)+1)^3)*(130*((n:ℝ)+1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
