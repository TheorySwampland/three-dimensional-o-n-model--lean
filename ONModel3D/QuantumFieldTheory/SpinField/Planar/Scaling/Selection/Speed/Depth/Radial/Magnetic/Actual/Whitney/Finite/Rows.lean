module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Compose
import Mathlib.Tactic.Positivity

/-! Evaluate each input test on the updated posterior. The common truncation can be shortened by its number of powers of the second potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {p q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w : ℝ}

def Accurate (p q : Law X) (H V f : X → ℝ) (d : ℕ) (w : ℝ) : Prop :=
  ∀ i ≤ d, |p.mean (V^i*f) - read d (response q H (V^i*f))| ≤ w^d

theorem raw (p : Law X) (V f : X → ℝ) (i : ℕ) :
    coeff i (series p V f) = p.mean (V^i*f) / i.factorial := by
  rw [div_eq_mul_inv,← p.mean_mul_const,Meet.Taylor.series_coeff]
  exact congrArg p.mean (funext fun x => by
    simp only [Pi.mul_apply,Pi.pow_apply,div_eq_mul_inv]
    ring)

theorem updated_size (h : Moment q I (4*w) H) (hw : 0 < w) (hd : d ≤ I)
    (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1) :
    Sized d w (limit d) (updated q H V f) := by
  intro n hn
  have hB := zero_lt_one.trans_le (cap_one d)
  rw [updated,diagonal_coeff,limit,mul_assoc]
  refine short (by rw [card_range]; omega) (by positivity) fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  refine (denominator ..).trans ?_
  have he := mixed_bound h hw hd ((Nat.sub_le n i).trans hn) (potential hV hf i)
  rwa [Nat.sub_add_cancel hi'] at he

theorem row_error (h : Moment q I (4*w) H) (hw : 0 < w) (hu : w ≤ 1) (hd : d ≤ I)
    (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1)
    (ha : Accurate p q H V f d w) (hi : i ≤ d) :
    |p.mean (V^i*f) - read (d-i) (response q H (V^i*f))| ≤ (1 + limit d) * w^d := by
  rw [add_mul,one_mul]
  refine (abs_sub_le _ (read d (response q H (V^i*f))) _).trans ?_
  exact add_le_add (ha i hi)
    (row hi hw hu (fun _ hn => mixed_bound h hw hd hn (potential hV hf i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
