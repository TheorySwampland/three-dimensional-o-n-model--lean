module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Rows
import Mathlib.Tactic.Positivity

/-! Both main terms of the updated quotient are determined within the same homogeneous error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w : ℝ}

def charge (d : ℕ) := length d * (1 + limit d)

theorem charge_pos (d : ℕ) : 0 < charge d := by
  have h₁ := zero_lt_one.trans_le (length_one d)
  have h₂ := zero_lt_one.trans_le (limit_one d)
  exact mul_pos h₁ (by positivity)

theorem comparison (h : Moment q I (4*w) H) (hw : 0 < w) (hu : w ≤ 1) (hd : d ≤ I)
    (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1)
    (ha : Accurate p q H V f d w) :
    |read d (series p V f) - read d (updated q H V f)| ≤ charge d * w^d := by
  have h₂ := zero_lt_one.trans_le (limit_one d)
  rw [updated,read_diagonal,WordJet.read,← sum_sub_distrib,charge,mul_assoc]
  refine short (by rw [card_range]) (by positivity) fun i hi => ?_
  rw [raw,← sub_div]
  exact (denominator ..).trans (row_error h hw hu hd hV hf ha (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem corrected (h : Moment q I (4*w) H) (h' : Moment q I (4*w) (H+V))
    (hw : 0 < w) (hu : w ≤ 1) (hd : d ≤ I)
    (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1) :
    |read d (response q (H+V) f) * read d (updated q H V 1) -
      read d (updated q H V f)| ≤ excess d * w^d := by
  have he := product ((bounded h' hw hd hf).raise hw.le)
    (updated_size h hw hd hV (f := 1) (fun _ => by simp)) hw hu
  rwa [composition] at he

theorem original (h : Moment p I (4*w) V) (hw : 0 < w) (hu : w ≤ 1) (hd : d ≤ I)
    (hf : ∀ x, |f x| ≤ 1) :
    |read d (response p V f) * read d (partition p V) -
      read d (series p V f)| ≤ excess d * w^d := by
  have he := product ((bounded h hw hd hf).raise hw.le)
    ((normalizer_bound h hw hd).raise hw.le) hw hu
  rwa [Meet.Taylor.multiply] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
