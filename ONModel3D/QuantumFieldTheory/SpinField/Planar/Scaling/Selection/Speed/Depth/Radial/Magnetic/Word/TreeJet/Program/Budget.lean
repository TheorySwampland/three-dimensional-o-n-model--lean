module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each partial program is charged by the same count as a sealed program. Ordinary scalar factors are never counted twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network Network.Diagram
open Forest (children subtree roots)
open Cut (Atom Key Program Scheme)
open scoped Classical Topology

variable {s : Shape} {α β κ : Type} [Fintype κ] {A B : ℝ} {x : Data s}
    {L k j n : ℕ} {H K D M r η ε : ℝ}
    {U : Scheme s α β κ} {P : Program α β}

def steps (L : ℕ) (A B : ℝ) (x : Data s) (i : Branch s) :=
  ∑ v ∈ subtree A B x univ i, Scheme.count L v

def below (L : ℕ) (A B : ℝ) (x : Data s) (p : Option (Branch s)) :=
  ∑ i ∈ children A B x univ p, steps L A B x i

def full (L : ℕ) (s : Shape) := endpoints s + marks s * Cut.Wall.size L

theorem steps_eq (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (i : Branch s) :
    steps L A B x i = Scheme.count L i + below L A B x (some i) :=
  (Forest.sum_subtree hx hA hB (mem_univ i) (Scheme.count L)).symm

theorem roots_eq (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) :
    below L A B x none = full L s := by
  change (∑ i ∈ roots A B x univ, steps L A B x i) = _
  unfold steps
  rw [Forest.sum_roots_subtree hx hA hB]
  simp only [Scheme.count,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,mul_one,← sum_mul,Forest.sum_length,
    Forest.card_branch,full]

theorem steps_le (i : Branch s) : steps L A B x i ≤ full L s := by
  refine (sum_le_sum_of_subset (subset_univ _)).trans_eq ?_
  simp only [Scheme.count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← sum_mul,
    Forest.sum_length,Forest.card_branch,full]

def spent (L : ℕ) (A B : ℝ) (x : Data s) (i : Chain s) (j : ℕ) :=
  below L A B x (some (.inr i)) + j * Cut.Wall.size L

def partialCode (U : Scheme s α β κ) (A B : ℝ) (x : Data s) (i : Chain s) (j : ℕ) :=
  Cut.Wall.packet (U.wall i) (Scheme.merge (children A B x univ (some (.inr i)))
    (U.branch A B x)) j

theorem spent_succ (i : Chain s) :
    spent L A B x i j + 1 ≤ spent L A B x i (j+1) := by
  rw [spent,spent,Nat.succ_mul,Cut.Wall.size]
  omega

theorem spent_last (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (i : Chain s) :
    spent L A B x i (s.2.2 i+1) ≤ steps L A B x (.inr i) := by
  rw [steps_eq hx hA hB,Scheme.count,Forest.length,spent]
  omega

theorem spent_wall (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (i : Chain s)
    (hj : j < s.2.2 i+1) :
    L + spent L A B x i j ≤ full L s := by
  refine le_trans ?_ ((spent_last hx hA hB i).trans (steps_le _))
  have ht := Nat.mul_le_mul_right (Cut.Wall.size L) hj
  rw [Nat.succ_mul] at ht
  unfold spent
  unfold Cut.Wall.size at *
  omega

theorem full_budget (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (hu : U.Bounded L H) :
    (U.program A B x).Budget (full L s) (Cut.Wall.fee κ H ^ full L s) := by
  refine (hu.program hx hA hB).mono le_rfl (pow_le_pow_right₀ (Cut.Wall.fee_ge ..) ?_)
  exact (Nat.le_mul_of_pos_right _ (by unfold Cut.Wall.size; omega)).trans (Nat.le_add_left ..)

theorem paid_branch (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hu : U.Bounded L H) (i : Branch s) :
    (U.branch A B x i).Budget (steps L A B x i) (Cut.Wall.fee κ H ^ steps L A B x i) := by
  refine (hu.branch hx hA hB i).mono le_rfl (pow_le_pow_right₀ (Cut.Wall.fee_ge ..) ?_)
  unfold steps
  exact sum_le_sum fun v _ => (Nat.le_mul_of_pos_right (Forest.length v)
    (by unfold Cut.Wall.size; omega : 0 < Cut.Wall.size L)).trans (Nat.le_add_left ..)

theorem partial_budget (hx : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hu : U.Bounded L H) (i : Chain s) (hj : j ≤ s.2.2 i+1) :
    (partialCode U A B x i j).Budget (spent L A B x i j)
      (Cut.Wall.fee κ H ^ spent L A B x i j) := by
  let Z := children A B x univ (some (.inr i))
  have hv := Scheme.merge_budget (D := Z) (P := U.branch A B x) (n := steps L A B x)
    (m := steps L A B x) (C := Cut.Wall.fee κ H) fun v _ => paid_branch hx hA hB hu v
  refine (Cut.Wall.packet_budget (W := U.wall i) j hv
    (fun k hk => hu i k (hk.trans_le hj))).mono le_rfl ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (Cut.Wall.fee_ge ..)
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right j (by unfold Cut.Wall.size; omega)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
