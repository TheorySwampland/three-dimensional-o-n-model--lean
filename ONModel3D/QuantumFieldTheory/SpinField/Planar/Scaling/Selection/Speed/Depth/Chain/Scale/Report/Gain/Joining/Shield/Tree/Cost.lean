module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The weighted enumeration satisfies a quadratic
recursion. The bound is uniform in the number of available levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

open Sweep (cost cost_nonneg cost_union cost_list Limited)

def arity (G : Grid E) : ℝ := (G.constant * 513^3)^2

theorem pair_count (G : Grid E) (z : E) (hr : 0 < r) :
    ((pairs G z r).card:ℝ) ≤ arity G := by
  let U := G.net z (2*r) (r/256)
  have hm : (pairs G z r).card ≤ (U ×ˢ U).card := card_le_card (filter_subset _ _)
  rw [card_product] at hm
  have hh : (U.card:ℝ) ≤ G.constant*513^3 := by
    have h := G.count z (2*r) (r/256) (by positivity) (by positivity)
    rwa [show (1:ℝ)+2*r/(r/256) = 513 by field_simp; ring] at h
  exact (Nat.cast_le.mpr hm).trans (by
    rw [Nat.cast_mul,arity,← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _)

variable [Fintype T] {M D ρ α : ℝ}

structure Density (B : Balls T E) (m : ℕ) (M D : ℝ) : Prop where
  small : ∀ z r, 0 < r → ((eligible B z r 1).card:ℝ) ≤ M
  large : ∀ z r, 0 < r → ((eligible B z r (2*m)).card:ℝ) ≤ D

theorem limited (h : Density B m M D) (hd : 0 ≤ D) (hr : 0 < r) :
    Limited (family G B m n z r) D := by
  intro w hw
  induction n generalizing w z r with
  | zero => simp [family] at hw
  | succ n ih =>
    rcases mem_family.mp hw with (⟨i,hi,rfl⟩|rfl)|⟨x,y,⟨_,_,hf⟩,u,hu,v,hv,rfl⟩
    · simpa [point,Witness.tips] using hd
    · simpa [group,Witness.tips] using h.large z r hr
    exact merge_limited (separate hr hf hu hv).1 (ih (by positivity) _ hu) (ih (by positivity) _ hv)

theorem cost_bound (h : Density B m M D) (hρ : 0 ≤ ρ) (hα : 0 ≤ α)
    (he : (M+1)*ρ + arity G * α^2 ≤ α) (hr : 0 < r) :
    cost (family G B m n z r) ρ ≤ α := by
  induction n generalizing z r with
  | zero => simpa [cost,family] using hα
  | succ n ih =>
    rw [family]
    refine (cost_union hρ _ _).trans ((add_le_add ?_ ?_).trans he)
    · rw [add_mul,one_mul]
      refine (cost_union hρ _ _).trans (add_le_add ?_ ?_)
      · refine (Sweep.image_cost (p := fun w : Witness T => ρ^w.tips)
          (fun _ => pow_nonneg hρ _) (eligible B z r 1) point).trans ?_
        simpa [point,Witness.tips] using mul_le_mul_of_nonneg_right (h.small z r hr) hρ
      simp [cost,group,Witness.tips]
    refine (cost_list hρ _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ pairs G z r, α^2 := by
        apply sum_le_sum
        rintro ⟨x,y⟩ hxy
        have hf := (mem_pairs.mp hxy).2.2
        rw [sq]
        refine (cost_join hρ ?_).trans (mul_le_mul (ih (z := x) (by positivity))
          (ih (z := y) (by positivity)) (cost_nonneg hρ _) hα)
        exact fun _ hu _ hv => (separate hr hf hu hv).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (pair_count G z hr) (sq_nonneg α)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
