module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise estimate of large-charge/encounter.md (9) for q = 2,
using the site indicators of large-charge/jointgate.md. The near-pair
alternative already bounds the square, so no further power is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion

def nearFactor (m : ℕ) : ℝ := 54 * ((m : ℝ)^2 + 4)^2

def tupleFactor (m : ℕ) : ℝ := 2 * ((m : ℝ)^2 + 4)^m

theorem nearFactor_nonneg (m : ℕ) : 0 ≤ nearFactor m := by
  unfold nearFactor
  positivity

theorem tupleFactor_nonneg (m : ℕ) : 0 ≤ tupleFactor m := by
  unfold tupleFactor
  positivity

variable {L l m R : ℕ} {v : ℝ}

private theorem square_le {N B T : ℝ} (hm : 3 ≤ m) (hv : 0 < v)
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (h : N^2 ≤ B ∨ N^m ≤ T) :
    N^2 ≤ B + v * N + T / v^(m-2) := by
  have ht : 0 ≤ T / v^(m-2) := by positivity
  rcases h with hb | hm'
  · exact hb.trans ((le_add_of_nonneg_right (mul_nonneg hv.le hN)).trans
      (le_add_of_nonneg_right ht))
  rcases le_total N v with hn | hn
  · have hi : N^2 ≤ v * N := by rw [sq]; exact mul_le_mul_of_nonneg_right hn hN
    exact hi.trans ((le_add_of_nonneg_left hB).trans (le_add_of_nonneg_right ht))
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg hB (mul_nonneg hv.le hN)))
  apply (le_div_iff₀ (pow_pos hv _)).mpr
  calc
    N^2 * v^(m-2) ≤ N^2 * N^(m-2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hn _) (sq_nonneg _)
    _ = N^m := by rw [← pow_add, show 2 + (m - 2) = m by omega]
    _ ≤ T := hm'

private theorem child_inter (s : Sample) (o : Site) (i : Fin 3 → Fin L) :
    (s.marks ∩ (cube o (L*l) ∩ box R)) ∩ cube (child o l i) l =
      s.marks ∩ (cube (child o l i) l ∩ box R) := by
  ext x
  simp only [Finset.mem_inter]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩,
    fun h => ⟨⟨h.1, child_cube_subset o l i h.2.1, h.2.2⟩, h.2.1⟩⟩

/-- Square estimate on one marked sample. The same marks are read in
every child, and the endpoint tests in the tuple term are retained. -/
theorem sample_step (hm : 3 ≤ m) (hl : 1 ≤ l) (hv : 0 < v) (o : Site) (s : Sample)
    (hs : let A := s.marks ∩ (cube o (L*l) ∩ box R)
          A.card^2 ≤ 2 * (m^2 + 4)^2 * nearCount A l ∨
          A.card^m ≤ 2 * (m^2 + 4)^m * tupleCount A s.first s.second s.endpt m l) :
    count (cube o (L*l) ∩ box R) s ^ 2 ≤
      nearFactor m * (∑ i : Fin 3 → Fin L, count (cube (child o l i) l ∩ box R) s ^ 2) +
      v * count (cube o (L*l) ∩ box R) s +
      (tupleFactor m / v^(m-2)) * tuples (cube o (L*l) ∩ box R) m l s := by
  have hn := nearFactor_nonneg m
  have ht := tupleFactor_nonneg m
  rw [div_mul_eq_mul_div]
  refine square_le hm hv (Nat.cast_nonneg _)
    (mul_nonneg hn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg ht (Nat.cast_nonneg _)) ?_
  rcases hs with h | h
  · left
    let A := s.marks ∩ (cube o (L*l) ∩ box R)
    have ha : A ⊆ cube o (L*l) := fun _ hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
    have hnear := nearCount_le hl ha
    have hsq : (A.card : ℝ)^2 ≤ 2 * ((m : ℝ)^2 + 4)^2 * nearCount A l := by
      exact_mod_cast h
    unfold A at hnear
    simp only [child_inter] at hnear
    refine hsq.trans ((mul_le_mul_of_nonneg_left hnear (by positivity)).trans_eq ?_)
    unfold nearFactor count
    ring
  · right
    unfold count tupleFactor tuples
    exact_mod_cast h

/-- The square, first moment and tuple count are evaluated by one
positive linear functional, without any normalization of its total mass. -/
theorem map_step {W : (Sample → ℝ) →ₗ[ℝ] ℝ} (hW : Monotone W)
    (o : Site) (h : ∀ s : Sample, count (cube o (L*l) ∩ box R) s ^ 2 ≤
      nearFactor m * (∑ i : Fin 3 → Fin L, count (cube (child o l i) l ∩ box R) s ^ 2) +
      v * count (cube o (L*l) ∩ box R) s +
      (tupleFactor m / v^(m-2)) * tuples (cube o (L*l) ∩ box R) m l s) :
    W (fun s => count (cube o (L*l) ∩ box R) s ^ 2) ≤
      nearFactor m * (∑ i : Fin 3 → Fin L,
        W (fun s => count (cube (child o l i) l ∩ box R) s ^ 2)) +
      v * W (count (cube o (L*l) ∩ box R)) +
      (tupleFactor m / v^(m-2)) * W (tuples (cube o (L*l) ∩ box R) m l) := by
  have h' : (fun s => count (cube o (L*l) ∩ box R) s ^ 2) ≤
      nearFactor m • (∑ i : Fin 3 → Fin L,
        fun s => count (cube (child o l i) l ∩ box R) s ^ 2) +
      v • count (cube o (L*l) ∩ box R) +
      (tupleFactor m / v^(m-2)) • tuples (cube o (L*l) ∩ box R) m l := by
    intro s
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using h s
  simpa only [map_add, map_smul, map_sum, smul_eq_mul] using hW h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion
end
