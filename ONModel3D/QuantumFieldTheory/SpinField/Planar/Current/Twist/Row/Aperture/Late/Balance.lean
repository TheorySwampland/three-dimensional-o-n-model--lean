module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Budget

/-! The two ordered errors use the same tolerance. A positive fraction
of the small clock can now be canceled on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N i j l : ℕ} {c D η ε r H : ℝ}

/-- Choose the coefficient of the small clock before shrinking the cell.
This also fixes the desired accuracy for the two ordered terms. -/
theorem parameters (he : 0 < ε) (hd : 0 < D) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ 4 * (c^2 * D + 4*η) = c * ε := by
  refine ⟨ε/(8*D), ε/(8*D)*ε/32,by positivity,by positivity,?_⟩
  field_simp
  ring

private theorem cancel {R S U T P : ℝ≥0∞} {X Y : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hd : 0 < D) (hx : 0 < X) (hy : 0 < Y)
    (he : 4 * (c^2 * D + 4*η) = c * ε)
    (h₀ : R ≤ 2 * (U * S))
    (h₁ : (ENNReal.ofReal c * ENNReal.ofReal Y) * S ≤
      2 * ((ENNReal.ofReal c * ENNReal.ofReal Y)^2 * T + 2 * P))
    (h₂ : U * T * ENNReal.ofReal Y ≤ ENNReal.ofReal (D * X))
    (h₃ : U * P ≤ ENNReal.ofReal (η * X * Y) + ENNReal.ofReal (η * X * Y)) :
    R ≤ ENNReal.ofReal (ε * X) := by
  let d := ENNReal.ofReal c * ENNReal.ofReal Y
  have hd' : d = ENNReal.ofReal (c*Y) := (ENNReal.ofReal_mul hc.le).symm
  have hp : d ≠ 0 := hd'.trans_ne (ENNReal.ofReal_pos.mpr (mul_pos hc hy)).ne'
  have ht : d ≠ ⊤ := hd'.trans_ne ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_right hp ht).mp ?_
  calc
    _ ≤ d * (2*(U*S)) := mul_le_mul_right h₀ d
    _ = 2 * (U * (d*S)) := by ring
    _ ≤ 2 * (U * (2 * (d^2*T + 2*P))) := by
      exact mul_le_mul_right (mul_le_mul_right h₁ _) _
    _ = 4 * (ENNReal.ofReal c ^ 2 * ENNReal.ofReal Y * (U*T*ENNReal.ofReal Y) +
        2*(U*P)) := by unfold d; ring
    _ ≤ 4 * (ENNReal.ofReal c ^ 2 * ENNReal.ofReal Y * ENNReal.ofReal (D*X) +
        2*(ENNReal.ofReal (η*X*Y) + ENNReal.ofReal (η*X*Y))) := by gcongr
    _ = ENNReal.ofReal (4 * (c^2*Y*(D*X)+2*(η*X*Y+η*X*Y))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (show 0 ≤ c^2*Y by positivity),
        ENNReal.ofReal_mul (show 0 ≤ c^2 by positivity), ENNReal.ofReal_pow hc.le,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_ofNat]
    _ = d * ENNReal.ofReal (ε*X) := by
      rw [hd',← ENNReal.ofReal_mul (mul_pos hc hy).le]
      congr 1
      linear_combination X*Y*he

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) (hη : 0 < η) (hd : 0 < D) (he : 0 < ε)
    (hpara : 4 * (c^2 * D + 4*η) = c * ε)
    (hi : i ≤ j) (hN : (V.C+2)*2^j ≤ N)
    (hr : 0 ≤ r) (hr' : r ≤ 2^l) (hH : r < H)
    (ht : ENNReal.ofReal (Contact.unit ν j) * incident V N i j * ENNReal.ofReal (Contact.clock ν i) ≤
      ENNReal.ofReal (D * Contact.clock ν j))
    (hp : ENNReal.ofReal (Contact.unit ν j) * prior V l j N ≤
      ENNReal.ofReal (η * Contact.clock ν j * Contact.clock ν i))
    (hx : Excursion.mass ν V N j (2*2^i) H ≤
      ENNReal.ofReal (η * Contact.clock ν j * Contact.clock ν i)) :
    Contact.returns ν V N j r H ≤ ε * Contact.clock ν j := by
  have ha := Contact.clock_pos hν j
  apply (ENNReal.ofReal_le_ofReal_iff (mul_pos he ha).le).mp
  exact cancel hc hη hd ha (Contact.clock_pos hν i) hpara (returned ν V N j hr hH)
    (one_price _ r H hi hN) ht ((pair_split ν N V hi hr' H).trans (add_le_add hp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
