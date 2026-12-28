module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Expectation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction

/-! The time spent at a marked site against one surviving ordinary
dipole. Interchanging the two walks places the time insertion
on the second residual graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open MeasureTheory NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open NonGaussian.Bridge.Sector (residual residual_nonneg)
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (y v i u w : I)

theorem follow (hq : 0 ≤ q) (a b : I) (p n : I → ℕ) :
    see G q a b (fun r => residual G r p n) ≤
      residual G q (p + Pi.single a 1) (n + Pi.single b 1) := by
  rw [Chain.extract G hq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    (((n + Pi.single b 1 : I → ℕ) j) : ℝ) *
      ∫ t, residual G (t 0) p (n + Pi.single b 1 - Pi.single j 1) ∂Marked.law G q a j)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => residual_nonneg ..))
      (Finset.mem_univ b))
  have he : n + Pi.single b 1 - Pi.single b 1 = n :=
    funext fun _ => add_tsub_cancel_right _ _
  rw [he]
  exact le_mul_of_one_le_left (integral_nonneg fun _ => residual_nonneg ..)
    (by simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem time_dipole (hq : 0 ≤ q) (hQ : q ≤ 1) :
    2 * see G q y v (fun r => (q i - r i) * response G r w u) ≤ six G q y v i u w := by
  have he : see G q w u (fun r => four G y v i i r) =
      ∫ t, pairResponse G (t 0) y v i ∂Marked.law G q w u := by
    exact integral_congr_ae ((Marked.law_bound G w u hq).mono fun t ht =>
      Sector.residual_pair G ht.1 y v i)
  refine le_trans ?_ (follow G hq w u (Pi.single v 1 + Pi.single y 1)
    (Pi.single i 1 + Pi.single i 1))
  change 2 * _ ≤ see G q w u (fun r => four G y v i i r)
  rw [he, see, ← Chain.switch_time G hq hQ, integral_div]
  exact le_of_eq (by ring)

theorem time_anchor (hq : 0 ≤ q) (hQ : q ≤ 1) :
    2 * see G q y v (fun r => (q i - r i) * response G r w u) * response G q v i ≤
      four G y v i u q * four G v w i i q +
      four G y v i i q * four G v w i u q :=
  (mul_le_mul_of_nonneg_right (time_dipole G y v i u w hq hQ) (response_nonneg ..)).trans
    (exchange G q y v i u w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
