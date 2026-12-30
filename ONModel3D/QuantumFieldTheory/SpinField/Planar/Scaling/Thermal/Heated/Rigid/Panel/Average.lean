module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Determinant

/-! Average the insertion estimate over all labels of the word
being inserted. A small mean response at degree k then makes the
mean determinant small at degree k+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Finset StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open scoped BigOperators

variable {β N g t D : ℝ} {r R k : ℕ} {ν : Collision.State} {p : Charge Site}

def mean (r k : ℕ) (w : Charge Site → ℝ) : ℝ :=
  𝔼 b : Labels r k, w (word Subtype.val b)

def Envelope (z : Charge Site → ℝ) (r : ℕ) (g D : ℝ) : Prop :=
  ∀ k, mean r k (fun q => normalized z g k q ^ 2) ≤ price D k

theorem mean_atom (r : ℕ) (w : Charge Site → ℝ) :
    (𝔼 i : Ends r, w (atom Subtype.val i)) = mean r 1 w := by
  rw [mean,← expect_word Subtype.val 0]
  simp only [word_zero,mul_one,Fintype.expect_const]

theorem mean_both (r k : ℕ) (w : Charge Site → ℝ) :
    (𝔼 i : Ends r, 𝔼 b : Labels r k, both w (atom Subtype.val i) (word Subtype.val b)) =
      mean r (k+1) w := by
  simp only [both,← expect_div,expect_add_distrib]
  rw [expect_word,expect_word_div,mean]
  ring

private theorem mean_two (r k : ℕ) (w : Charge Site → ℝ) :
    (𝔼 i : Ends r, 𝔼 j : Ends r, 𝔼 b : Labels r k,
      both w (atom Subtype.val i * atom Subtype.val j) (word Subtype.val b)) =
      mean r (k+2) w := by
  rw [mean,← expect_word Subtype.val (k+1)]
  refine expect_congr rfl fun i _ => ?_
  have h := mean_both r k (fun q => w (atom Subtype.val i * q))
  simpa only [mean,both,mul_assoc,mul_div_assoc] using h

private theorem mean_debit (r k : ℕ) (z : Charge Site → ℝ) (g : ℝ) :
    (𝔼 b : Labels r k, 𝔼 i : Ends r, 𝔼 j : Ends r, debit z g k (word Subtype.val b)
      (atom Subtype.val i * atom Subtype.val j)) =
      mean r 2 (fun q => normalized z g 2 q ^ 2) +
        mean r (k+2) (fun q => normalized z g (k+2) q ^ 2) := by
  let _ : Nonempty (Point r) := ⟨⟨0,Critical.mem_box_norm.mpr (by simp)⟩⟩
  simp only [debit,expect_add_distrib,Fintype.expect_const]
  refine congrArg₂ (· + ·) (expect_atoms Subtype.val (fun q => normalized z g 2 q ^ 2)) ?_
  rw [expect_comm,← mean_two]
  exact expect_congr rfl fun _ _ => expect_comm ..

theorem Envelope.mean_toll {z : Charge Site → ℝ} (h : Envelope z r g D) (k : ℕ) :
    (𝔼 b : Labels r k, 𝔼 i : Ends r, 𝔼 j : Ends r, toll z g k (word Subtype.val b) i j) ≤
      2 * (price D 2 + price D (k+2)) := by
  have hb (b : Labels r k) :
      (𝔼 i : Ends r, 𝔼 j : Ends r, debit z g k (word Subtype.val b)
        (atom Subtype.val i / atom Subtype.val j)) =
      𝔼 i : Ends r, 𝔼 j : Ends r, debit z g k (word Subtype.val b)
        (atom Subtype.val i * atom Subtype.val j) :=
    (expect_atoms_div Subtype.val _).trans (expect_atoms Subtype.val _).symm
  simp only [toll,expect_add_distrib,hb,mean_debit]
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h 2) (h (k+2))) zero_le_two

private theorem split_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hc : c^2 ≤ 2 * a * b) : c ≤ a/t + t*b := by
  have he : 2 * a * b = 2 * (a/t) * (t*b) := by field_simp
  rw [he] at hc
  exact le_of_sq_le_sq (by nlinarith only [hc,sq_nonneg (a/t),sq_nonneg (t*b)]) (by positivity)

theorem Control.mean_discrepancy (h : Control β ν p r R N g)
    (he : Envelope (cap β R) r g D) (ht : 0 < t) (k : ℕ) :
    (𝔼 b : Labels r k, 𝔼 i : Ends r, |discrepancy (readCharge ν) (value ν p N) g k
      (word Subtype.val b) (atom Subtype.val i)|) ≤
      mean r k (normalized (value ν p N) g k) / t + t * (2 * (price D 2 + price D (k+2))) := by
  have hh (b : Labels r k) := split_le (h.nonneg _ _)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => toll_nonneg ..) ht
    (h.determinant (k := k) (q := word Subtype.val b) ⟨b,rfl⟩)
  refine (expect_le_expect fun b _ => hh b).trans ?_
  rw [expect_add_distrib,← expect_div,← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he.mean_toll k) ht.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
