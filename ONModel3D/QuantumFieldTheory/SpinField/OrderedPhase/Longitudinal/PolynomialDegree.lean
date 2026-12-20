module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Encoding

/-! Single-site readings in the joint long-wave limit of embedding/polynomial.md
and longitudinal-zero/short.md, lines 5–15. The empty word contributes a
constant. Every word of length one through four has its own encoded coordinate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram.PolynomialField
open scoped InnerProductSpace

variable {N : ℕ+}

/-- Real linear combinations of coordinate words of length at most `d`. -/
inductive DegreeLE (d : ℕ) : (Spin N → ℝ) → Prop where
  | word {k : ℕ} (hk : k ≤ d) (p : Fin k → Fin N) :
      DegreeLE d (fun s => ∏ i, s.val (p i))
  | add {F G : Spin N → ℝ} (h : DegreeLE d F) (g : DegreeLE d G) :
      DegreeLE d (fun s => F s + G s)
  | smul {F : Spin N → ℝ} (h : DegreeLE d F) (c : ℝ) :
      DegreeLE d (fun s => c * F s)

namespace DegreeLE

variable {d e : ℕ} {F G : Spin N → ℝ}

theorem congr (h : DegreeLE d F) (he : ∀ s, F s = G s) : DegreeLE d G :=
  funext he ▸ h

theorem mono (h : DegreeLE d F) (hde : d ≤ e) : DegreeLE e F := by
  induction h with
  | word hk p => exact word (hk.trans hde) p
  | add _ _ ih ig => exact ih.add ig
  | smul _ c ih => exact ih.smul c

theorem const (c : ℝ) : DegreeLE d (fun _ : Spin N => c) := by
  simpa only [Fintype.prod_empty, mul_one] using
    (word (N := N) (Nat.zero_le d) Fin.elim0).smul c

theorem coordinate (i : Fin N) : DegreeLE 1 (fun s : Spin N => s.val i) := by
  simpa only [Fin.prod_univ_one] using word (N := N) (le_refl 1) (fun _ => i)

theorem neg (h : DegreeLE d F) : DegreeLE d (fun s => -F s) := by
  simpa only [neg_one_mul] using h.smul (-1)

theorem sub (h : DegreeLE d F) (g : DegreeLE d G) :
    DegreeLE d (fun s => F s - G s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type*} (t : Finset ι) {f : ι → Spin N → ℝ}
    (h : ∀ i ∈ t, DegreeLE d (f i)) : DegreeLE d (fun s => ∑ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem inner (b : SpinSpace N) : DegreeLE 1 (fun s : Spin N => ⟪b,s.val⟫_ℝ) := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact sum Finset.univ (f := fun i s => b i * s.val i) fun i _ => (coordinate i).smul (b i)

theorem mul (h : DegreeLE d F) (g : DegreeLE e G) :
    DegreeLE (d + e) (fun s => F s * G s) := by
  induction h with
  | word hk p =>
    induction g with
    | word hl q =>
      simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] using
        word (Nat.add_le_add hk hl) (Fin.append p q)
    | add _ _ ih ig => simpa only [mul_add] using ih.add ig
    | smul _ c ih => simpa only [mul_left_comm] using ih.smul c
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | smul _ c ih => simpa only [mul_assoc] using ih.smul c

theorem pow (h : DegreeLE d F) (k : ℕ) : DegreeLE (d * k) (fun s => F s ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact const 1
  | succ k ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.mul h

theorem isPolynomial (h : DegreeLE d F) : IsPolynomial F := by
  induction h with
  | word _ p =>
    exact IsPolynomial.prod Finset.univ (f := fun i s => s.val (p i))
      (fun i _ => IsPolynomial.coordinate (p i))
  | add _ _ ih ig => exact ih.add ig
  | smul _ c ih => exact ih.smul c

/-- Recover a bounded-degree reading from the four tensor powers. The factor
two cancels the half in each coordinate of `encode`. -/
theorem represents (h : DegreeLE d F) (hd : d ≤ 4) :
    ∃ (c : ℝ) (b : SpinSpace (width N)), ∀ s, F s = c + ⟪b,(encode N s).val⟫_ℝ := by
  induction h with
  | @word k hk p =>
    cases k with
    | zero => exact ⟨1, 0, fun s => by simp⟩
    | succ k =>
      let w : Word N := ⟨⟨k, hk.trans hd⟩, p⟩
      refine ⟨0, EuclideanSpace.single (index N w) 2, fun s => ?_⟩
      rw [zero_add, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, encode_apply]
      change (∏ i, s.val (p i)) = 2 * (1 / 2 * ∏ i, s.val (p i))
      rw [← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  | add _ _ ih ig =>
    obtain ⟨c, b, hb⟩ := ih
    obtain ⟨a, v, hv⟩ := ig
    refine ⟨c + a, b + v, fun s => ?_⟩
    simp only [hb, hv, inner_add_left]
    rw [add_add_add_comm]
  | smul _ a ih =>
    obtain ⟨c, b, hb⟩ := ih
    refine ⟨a * c, a • b, fun s => ?_⟩
    simp only [hb, mul_add, real_inner_smul_left]

end DegreeLE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
