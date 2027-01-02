module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one numerical bound through the prescribed order, retaining all powers of the small physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

variable {X : Type} [Fintype X] {q : Law X} {H V f : X → ℝ}
    {d I n i : ℕ} {w M : ℝ}

def cap (d : ℕ) : ℝ := 24^d
def length (d : ℕ) : ℝ := (d:ℝ)+1
def limit (d : ℕ) : ℝ := length d * cap d

theorem cap_one (d : ℕ) : 1 ≤ cap d := one_le_pow₀ (by norm_num)
theorem length_one (d : ℕ) : 1 ≤ length d := le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem cap_le (d : ℕ) : cap d ≤ limit d :=
  le_mul_of_one_le_left (zero_le_one.trans (cap_one d)) (length_one d)
theorem limit_one (d : ℕ) : 1 ≤ limit d := (cap_one d).trans (cap_le d)

def Sized (d : ℕ) (w M : ℝ) (F : PowerSeries ℝ) : Prop :=
  ∀ n ≤ d, |coeff n F| ≤ M * w^n

theorem normalizer_bound (h : Moment q I (4*w) H) (hw : 0 < w) (hd : d ≤ I) :
    Sized d w (cap d) (partition q H) := by
  intro n hn
  refine (normalizer h hw (hn.trans hd)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8)
    (by norm_num : (8:ℝ) ≤ 24) n).trans (pow_le_pow_right₀ (by norm_num) hn))
    (pow_nonneg hw.le _)

theorem mixed_bound (h : Moment q I (4*w) H) (hw : 0 < w) (hd : d ≤ I)
    (hn : n ≤ d) (hf : ∀ x, |f x| ≤ w^i) :
    |coeff n (response q H f)| ≤ cap d * w^(n+i) := by
  refine (expand_bound h hw (hn.trans hd) hf (pow_nonneg hw.le _)).trans ?_
  calc
    _ = (24:ℝ)^n * w^(n+i) := by
      rw [show (24:ℝ) = 3*8 by norm_num,mul_pow,mul_pow,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (pow_nonneg hw.le _)

theorem bounded (h : Moment q I (4*w) H) (hw : 0 < w) (hd : d ≤ I)
    (hf : ∀ x, |f x| ≤ 1) : Sized d w (cap d) (response q H f) := by
  intro n hn
  simpa only [Nat.add_zero] using mixed_bound h hw hd hn (i := 0)
    (f := f) (fun x => by simpa using hf x)

omit [Fintype X] in
theorem potential (hV : ∀ x, |V x| ≤ w) (hf : ∀ x, |f x| ≤ 1) (i : ℕ) (x : X) :
    |(V^i*f) x| ≤ w^i := by
  rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (hf x)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (hV x) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
