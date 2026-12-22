module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.State

/-! Strip ordinary positive labels while leaving a fixed terminal
cluster. Counting uses labelled occurrences, including repetitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

variable {U V : ℝ} {P N R T : List Site} {x y : Site}

theorem tail_of_perm (h : N.Perm (y::T)) : y ∈ N ∧ T ⊆ N :=
  ⟨h.mem_iff.mpr List.mem_cons_self,fun _ hz => h.mem_iff.mpr (List.mem_cons_of_mem _ hz)⟩

namespace State
variable (J : State)

theorem peel (P N R : List Site) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hn : P.length + R.length = N.length)
    (hu : ∀ x ∈ P, ∀ y ∈ N, J.pair x y ≤ U)
    (ht : ∀ T : List Site, T ⊆ N → R.length = T.length → J.read (labels R / labels T) ≤ V) :
    J.read (labels (P++R) / labels N) ≤ N.length.factorial * U^P.length * V := by
  induction P generalizing N with
  | nil =>
    rw [List.nil_append,List.length_nil,pow_zero,mul_one]
    exact (ht _ (List.Subset.refl _) (by simpa using hn)).trans (le_mul_of_one_le_left hV
      (by exact_mod_cast Nat.factorial_pos N.length))
  | cons x P ih =>
    rw [List.cons_append,List.length_cons]
    rw [List.length_cons] at hn
    refine (J.plain _ x (P++R) N rfl).trans ?_
    have hp : 0 < N.length := by omega
    have hf : N.length.factorial = N.length * (N.length-1).factorial := by
      simpa only [Nat.sub_add_cancel hp] using Nat.factorial_succ (N.length-1)
    refine (cut_bound (C := ((N.length-1).factorial:ℝ) * U^P.length * V * U) ?_).trans_eq ?_
    · intro y T he
      obtain ⟨hy,hs⟩ := tail_of_perm he
      have hh := he.length_eq
      rw [List.length_cons] at hh
      have hv := ih T (by omega) (fun z hz b hb => hu z (List.mem_cons_of_mem x hz) b (hs hb))
        (fun d hd => ht _ (fun _ he => hs (hd he)))
      rw [show T.length = N.length - 1 by omega] at hv
      exact mul_le_mul hv (hu _ List.mem_cons_self _ hy) (J.nonneg _) (by positivity)
    · rw [hf,Nat.cast_mul,pow_succ]
      ring

theorem ordinary (P N : List Site) (hU : 0 ≤ U)
    (hn : P.length = N.length) (hu : ∀ x ∈ P, ∀ y ∈ N, J.pair x y ≤ U) :
    J.read (labels P / labels N) ≤ P.length.factorial * U^P.length := by
  have h := J.peel P N [] hU zero_le_one (by simpa using hn) hu (by
    intro T _ ht
    rw [List.length_nil,eq_comm,List.length_eq_zero_iff] at ht
    rw [ht,div_self',J.one])
  simpa only [List.append_nil,mul_one,← hn] using h

theorem doubled (x : Site) (P N : List Site) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hn : P.length+2 = N.length) (hp : ∀ z ∈ P, ∀ y ∈ N, J.pair z y ≤ U)
    (hv : ∀ y ∈ N, ∀ z ∈ N, J.visit x y z ≤ V) :
    J.read (labels (P++[x,x]) / labels N) ≤ N.length.factorial * U^P.length * V := by
  apply J.peel _ _ _ hU hV hn hp
  intro T ht hh
  match T with
  | [y,z] =>
    simpa only [visit,labels_cons,labels_nil,mul_one,sq] using
      hv y (ht (by simp)) z (ht (by simp))
  | [] | [_] | _::_::_::_ =>
    simp only [List.length_cons,List.length_nil] at hh
    omega

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
