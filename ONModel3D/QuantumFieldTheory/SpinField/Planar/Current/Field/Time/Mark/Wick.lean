module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Pull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the ordinary pairing inequality before estimating it. One or
two positive legs can be reserved at the same center. In the unbalanced
row a single partner may be the terminal field vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Bridge.Arm
open Twist.Row.Label.Moment (total)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    (D : Finset Site) (P : Site → V)

theorem sample_pull (x : V) (L : List V) (k r : ℕ)
    (hl : k + r = L.length) :
    sample R D P (k+1) (labels (x :: L)) ≤
      r * (R.moment x 1 * sample R D P (k+1) (labels L)) +
      ((k:ℝ)+1) * sample R D P 1 (evaluation x) * sample R D P k (labels L) := by
  let F (Z : List V) := r * (R.moment x 1 * R.read (labels L / labels Z)) +
    legSum Z (fun z => R.read (evaluation x / evaluation z) *
      R.read (labels L * evaluation z / labels Z))
  refine le_trans (b := total D P (k+1) F)
    (Finset.sum_le_sum (fun a _ => pull R x L _ r (by rw [List.length_ofFn]; omega))) ?_
  unfold F
  rw [total_add,total_mul,total_mul,sample_remove,sample_one]
  exact le_rfl

variable {D P} {H f A : ℝ} {b : ℕ} {B : List V}

/-- Reserve a fixed final row. The first inequality is its neutral
estimate, multiplied by the field budget. The second leaves one
unpaired field end. -/
theorem wick (hH : 0 ≤ H) (hf : 0 ≤ f) (hA : 0 ≤ A)
    (hb : B.length = b+1)
    (h₀ : f * sample R D P (b+1) (labels B) ≤ H*A)
    (h₁ : sample R D P b (labels B) ≤ A)
    (X : List V) (hm : ∀ x ∈ X, R.moment x 1 ≤ f)
    (hp : ∀ x ∈ X, sample R D P 1 (evaluation x) ≤ H) :
    f * sample R D P (b + X.length + 1) (labels (X ++ B)) ≤
      ((b + X.length + 1).factorial : ℝ) * H^(X.length+1) * A ∧
    sample R D P (b + X.length) (labels (X ++ B)) ≤
      ((b + X.length + 1).factorial : ℝ) * H^X.length * A := by
  induction X with
  | nil =>
    have he : (1:ℝ) ≤ (b+1).factorial := by exact_mod_cast Nat.factorial_pos _
    simp only [List.length_nil,List.nil_append,Nat.add_zero,Nat.zero_add,pow_one,pow_zero,mul_one]
    exact ⟨h₀.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hH he) hA),
      h₁.trans (le_mul_of_one_le_left hA he)⟩
  | cons x X ih =>
    obtain ⟨h₀',h₁'⟩ := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
      (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    let k := b + X.length
    have hL : (X ++ B).length = k+1 := by rw [List.length_append,hb]; unfold k; omega
    have hpx := hp x List.mem_cons_self
    have hmx := hm x List.mem_cons_self
    simp only [List.length_cons,List.cons_append,← Nat.add_assoc]
    constructor
    · have h := sample_pull R D P x (X ++ B) (k+1) 0 (by omega)
      rw [Nat.cast_zero,zero_mul,zero_add] at h
      refine (mul_le_mul_of_nonneg_left h hf).trans ?_
      rw [mul_left_comm f]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpx (by positivity)) h₀'
        (mul_nonneg hf (sample_nonneg ..)) (by positivity)).trans_eq ?_
      rw [Nat.factorial_succ (b + X.length + 1),pow_succ H (X.length+1)]
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,k]
      ring
    · have h := sample_pull R D P x (X ++ B) k 1 hL.symm
      rw [Nat.cast_one,one_mul] at h
      have hi := (mul_le_mul_of_nonneg_right hmx (sample_nonneg R D P _ _)).trans h₀'
      refine h.trans ((add_le_add hi (mul_le_mul (mul_le_mul_of_nonneg_left hpx (by positivity))
        h₁' (sample_nonneg ..) (by positivity))).trans_eq ?_)
      rw [Nat.factorial_succ (b + X.length + 1),pow_succ]
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,k]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
