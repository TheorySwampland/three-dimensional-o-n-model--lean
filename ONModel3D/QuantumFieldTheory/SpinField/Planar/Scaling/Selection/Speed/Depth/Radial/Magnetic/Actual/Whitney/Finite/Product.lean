module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Short
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The discarded terms of a product all have degree above the cutoff, including both ends of each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {d n i : ℕ} {w M : ℝ} {F G : PowerSeries ℝ}

def excess (d : ℕ) := length d * (length d * (limit d * limit d))

theorem excess_pos (d : ℕ) : 0 < excess d := by
  have h₁ := zero_lt_one.trans_le (length_one d)
  have h₂ := zero_lt_one.trans_le (limit_one d)
  unfold excess
  positivity

theorem product (hF : Sized d w (limit d) F) (hG : Sized d w (limit d) G)
    (hw : 0 < w) (hu : w ≤ 1) :
    |read d F * read d G - read d (F*G)| ≤ excess d * w^d := by
  have h₁ := zero_lt_one.trans_le (length_one d)
  have h₂ := zero_lt_one.trans_le (limit_one d)
  rw [WordJet.read_mul_sub,excess,mul_assoc,mul_assoc (length d)]
  refine short (by rw [card_range]) (by positivity) fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  refine short (by rw [Nat.card_Ico]; omega) (by positivity) fun j hj => ?_
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  rw [abs_mul]
  refine (mul_le_mul (hF i hi') (hG j (Nat.le_of_lt_succ hj')) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le hu (by omega)) (by positivity)

theorem row {i : ℕ} (hi : i ≤ d) (hw : 0 < w) (hu : w ≤ 1)
    (h : ∀ n ≤ d, |coeff n F| ≤ cap d * w^(n+i)) :
    |read d F - read (d-i) F| ≤ limit d * w^d := by
  have hc := zero_lt_one.trans_le (cap_one d)
  rw [WordJet.read,WordJet.read,← sum_Ico_eq_sub (fun j => coeff j F) (by omega : d-i+1 ≤ d+1),limit,mul_assoc]
  refine short (by rw [Nat.card_Ico]; omega) (by positivity) fun j hj => ?_
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  exact (h j (Nat.le_of_lt_succ hj')).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.le hu (by omega)) hc.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
