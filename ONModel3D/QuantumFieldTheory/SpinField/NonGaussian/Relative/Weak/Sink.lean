module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Peel

/-! The outside endpoint is kept in the second copy. Its radius
is paid once, including when it is paired off before the final label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)

open Dipole.Label (cut_cons)

variable {U V Z a : ℝ} {x w : Site} {P N : List Site}

namespace State
variable (J : State)

theorem sink (w : Site) (P N R : List Site) (ha : 0 ≤ a)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hZ : 0 ≤ Z) (hn : P.length+R.length = N.length+1)
    (hp : ∀ x ∈ P, ∀ y ∈ N, J.pair x y ≤ U)
    (hw : ∀ x ∈ P, V * (a * J.pair x w) ≤ U * Z)
    (ht : ∀ T : List Site, T ⊆ N → R.length = T.length → J.read (labels R / labels T) ≤ V)
    (hs : ∀ T : List Site, T ⊆ N → R.length = T.length+1 →
      a * J.read (labels R / labels (w::T)) ≤ Z) :
    a * J.read (labels (P++R) / labels (w::N)) ≤ (N.length+1).factorial * U^P.length * Z := by
  induction P generalizing N with
  | nil =>
    rw [List.nil_append,List.length_nil,pow_zero,mul_one]
    exact (hs _ (List.Subset.refl _) (by simpa using hn)).trans
      (le_mul_of_one_le_left hZ (by exact_mod_cast Nat.factorial_pos (N.length+1)))
  | cons x P ih =>
    rw [List.cons_append,List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,pow_succ]
    rw [List.length_cons] at hn
    have he := mul_le_mul_of_nonneg_left (J.plain _ x (P++R) (w::N) rfl) ha
    rw [cut_cons,mul_add] at he
    let B := (N.length.factorial:ℝ) * U^P.length * (U*Z)
    have hu (z) (hz : z ∈ P) := hp z (List.mem_cons_of_mem x hz)
    have h₁ := J.peel P N R hU hV (by omega) hu ht
    have hh : a * (J.read (labels (P++R) / labels N) * J.pair x w) ≤ B := by
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha (J.nonneg _))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw _ List.mem_cons_self) (by positivity)
    refine he.trans ((add_le_add hh (show _ ≤ (N.length:ℝ) * B from ?_)).trans_eq
      (by unfold B; ring))
    have hcut : ∀ L : List Site, ∀ f : Site → List Site → ℝ,
        a * cut L f = cut L (fun y T => a * f y T) := by
      intro L
      induction L with
      | nil => simp
      | cons z L ih => intro f; rw [cut_cons,mul_add,ih,cut_cons]
    rw [hcut]
    apply cut_bound
    intro y T hy
    obtain ⟨hy',hs'⟩ := tail_of_perm hy
    have heq := hy.length_eq
    rw [List.length_cons] at heq
    have hi := ih T (by omega) (fun z hz t he' => hu z hz t (hs' he'))
      (fun z hz => hw z (List.mem_cons_of_mem x hz))
      (fun d hd => ht _ (fun _ hk => hs' (hd hk)))
      (fun d hd => hs _ (fun _ hk => hs' (hd hk)))
    rw [← heq] at hi
    rw [← mul_assoc]
    exact (mul_le_mul hi (hp _ List.mem_cons_self _ hy') (J.nonneg _) (by positivity)).trans_eq
      (by unfold B; ring)

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
