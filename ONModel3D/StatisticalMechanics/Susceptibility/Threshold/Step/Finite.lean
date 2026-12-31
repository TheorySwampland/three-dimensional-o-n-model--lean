module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The insertion difference is the simultaneous translation difference
minus two first magnetic differences. The three terms are bounded at
the original scale. The insertion itself is only estimated at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open PhaseDiagram Direction Determinant
open Synchronous (Reading)
open Regular (delta PairBound TripleBound)
open QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement renaming step → axisStep
open Planar.Stress.Fixed.Construction.Displacement (add_mem step_mem)

variable {β C K a : ℝ} {p R r b : ℕ} {T : Finset Site}
    {x y z : Site} {X : Reading} {L : Test} {ν : Law}

def total (C K : ℝ) := 3 * budget C K

theorem total_nonneg (hc : 0 ≤ C) (hk : 1 ≤ K) : 0 ≤ total C K := by
  have hK := zero_le_one.trans hk
  unfold total budget
  positivity

private theorem budget_le (hc : 0 ≤ C) (hk : 1 ≤ K) : budget C K ≤ total C K := by
  have hK := zero_le_one.trans hk
  unfold total budget
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem three_terms {a b c d P : ℝ} (h₁ : |a - b| ≤ P)
    (h₂ : |a - c| ≤ P) (h₃ : |c - d| ≤ P) : |d - b| ≤ 3 * P := by
  rw [abs_sub_comm]
  refine (abs_sub_le _ a _).trans ?_
  rw [abs_sub_comm b a]
  exact (add_le_add h₁ ((abs_sub_le _ c _).trans (add_le_add h₂ h₃))).trans_eq (by ring)

private theorem shifted_gap (hr : 1 ≤ r) (h : ((16*r : ℕ):ℝ) < ‖x-z‖) (d : Fin 3) :
    ((8*r : ℕ):ℝ) < ‖x + axisStep d-z‖ := by
  have hj : ‖axisStep d‖ ≤ 1 := by simpa using Critical.mem_box_norm.mp (step_mem d)
  have he := norm_sub_le (x+axisStep d-z) (axisStep d)
  rw [show x+axisStep d-z-axisStep d = x-z by abel] at he
  push_cast at h ⊢
  linarith only [he,hj,h,show 1 ≤ (r:ℝ) by exact_mod_cast hr]

/-- The same costs hold throughout the given region, including one
additional lattice step in each direction. -/
structure Window (β : ℝ) (T : Finset Site) (ν : Law) (p R r b : ℕ)
    (K a : ℝ) (X : Reading) : Prop where
  pos : 1 ≤ r
  cost : 1 ≤ K
  component : ∀ x ∈ box (b+1), ∀ k, Prepared β T ν p R r K x (spin a k) 2
  insertion : ∀ y ∈ box (b+1), Prepared β T ν p R r K y X 0

namespace Window

variable (w : Window β T ν p R r b K a X) (h : Motion β T L ν p R C)
    (hx : x ∈ box b) (hz : z ∈ box b) (hs : ((16*r : ℕ):ℝ) < ‖x-z‖)
    (hy : y ∈ box b) (ht : ((16*r : ℕ):ℝ) < ‖y-x‖) (hu : ((16*r : ℕ):ℝ) < ‖y-z‖)

private theorem larger (hx : x ∈ box b) : x ∈ box (b+1) :=
  Critical.Cut.box_subset (Nat.le_succ _) hx

private theorem weak (h : ((16*r:ℕ):ℝ) < ‖x-z‖) : ((8*r:ℕ):ℝ) < ‖x-z‖ :=
  lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) h

include w h hx hz hs

theorem pair : PairBound R (total C K) (Step.pair L a [] []) x z := by
  have hb := h.base.pair_bound w.cost (w.component x (larger hx)) (w.component z (larger hz))
    (wall_disjoint w.pos (weak hs))
  have hc := budget_le h.base.nonneg w.cost
  exact ⟨hb.value.trans hc,fun d => (hb.first d).trans
    (div_le_div_of_nonneg_right hc (by positivity)),fun d => (hb.second d).trans
    (div_le_div_of_nonneg_right hc (by positivity)),fun d e => (hb.mixed d e).trans
    (div_le_div_of_nonneg_right hc (by positivity))⟩

include hy ht hu

private theorem first (d : Fin 3) :
    |delta d (fun u => Step.triple L X a [] [] [] u x z) y| ≤ total C K / R := by
  have hdx := add_mem hx (step_mem d)
  have hdy := add_mem hy (step_mem d)
  have h₁ := ((h.shifted d).magnetic w.cost (w.component _ (larger hx))
    (w.component _ (larger hz)) (wall_disjoint w.pos (weak hs))
    (w.insertion _ (larger hy)) (wall_disjoint w.pos (weak ht))
    (wall_disjoint w.pos (weak hu))).value
  have h₂ := (h.base.magnetic w.cost (w.component _ hdx)
    (w.component _ (larger hz)) (wall_disjoint w.pos (shifted_gap w.pos hs d))
    (w.insertion _ hdy) (wall_disjoint w.pos (by rw [add_sub_add_right_eq_sub]; exact weak ht))
    (wall_disjoint w.pos (shifted_gap w.pos hu d))).second d
  have h₃ := (h.base.magnetic w.cost (w.component _ (larger hx))
    (w.component _ (larger hz)) (wall_disjoint w.pos (weak hs))
    (w.insertion _ hdy) (wall_disjoint w.pos (shifted_gap w.pos ht d))
    (wall_disjoint w.pos (shifted_gap w.pos hu d))).first d
  rw [drift_triple,show budget (C/R) K = budget C K / R by unfold budget; ring] at h₁
  rw [total,mul_div_assoc]
  exact three_terms h₁ h₂ h₃

theorem triple : TripleBound R (total C K) (Step.triple L X a [] [] []) y x z := by
  have hb := h.base.magnetic w.cost (w.component x (larger hx)) (w.component z (larger hz))
    (wall_disjoint w.pos (weak hs)) (w.insertion _ (larger hy))
    (wall_disjoint w.pos (weak ht)) (wall_disjoint w.pos (weak hu))
  have hc := budget_le h.base.nonneg w.cost
  exact ⟨hb.value.trans hc,w.first h hx hz hs hy ht hu,
    fun d => (hb.first d).trans (div_le_div_of_nonneg_right hc (by positivity)),
    fun d => (hb.second d).trans (div_le_div_of_nonneg_right hc (by positivity))⟩

end Window

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
