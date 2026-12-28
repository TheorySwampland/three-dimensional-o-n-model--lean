module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Character

/-! # Transferring angular coefficients between two heights -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Complex (I)
open MeasureTheory
open Real (exp)

variable {F : ℂ → ℂ} {H w ε a b : ℝ} {m : ℕ} {k : ℤ}

/-- Transport in the direction that keeps the character contractive. -/
def Transfer (F : ℂ → ℂ) (H ε : ℝ) : Prop :=
  ∀ k : ℤ, ∀ a b : ℝ, |a| ≤ 2*H → |b| ≤ 2*H → (k : ℝ) * a ≤ k * b →
    ‖(exp (4 * (k : ℝ) * (a-b)) : ℂ) * coeff (row F a) k - coeff (row F b) k‖ ≤ ε

private theorem periodic_zero (hc : Charts F H w ε) (k : ℤ) (b : ℝ) :
    column (F * character k b) period = column (F * character k b) 0 := by
  funext u
  have he : F (coord period u) = F (coord 0 u) := by
    simpa only [zero_add, row] using hc.periodic u 0
  simp only [column, Pi.mul_apply, character_seam, he]

theorem Charts.transfer (hc : Charts F H w ε) (hε : 0 ≤ ε)
    (hm : 0 < m) (hw : period ≤ (m : ℝ) * w) :
    Transfer F H (m * (2 * (ε*w) + 2 * (ε*(4*H)))) := by
  intro k a b ha hb h
  have he := hc.period_bound hε ha hb hm hw (character_holo k b) (character_bound h)
  rw [contour, periodic_zero hc, add_sub_cancel_right, character_integral, character_integral,
    sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    mul_left_comm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos period_pos] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) period_one.le).trans he

def transport (a : ℤ → ℂ) (b : ℝ) (k : ℤ) :=
  (exp (-4 * (k : ℝ) * b) : ℂ) * a k

theorem norm_transport (a : ℤ → ℂ) (b : ℝ) (k : ℤ) :
    ‖transport a b k‖ = ‖a k‖ * exp (-4 * (k : ℝ) * b) := by
  rw [transport, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm]

theorem Transfer.low (h : Transfer F H ε) (hε : 0 ≤ ε) (hb : |b| ≤ H) (k : ℤ) :
    ‖coeff (row F b) k - transport (coeff (row F 0)) b k‖ ≤
      exp (4 * |(k : ℝ)| * H) * ε := by
  have hH := (abs_nonneg _).trans hb
  have hb' : |b| ≤ 2*H := by linarith only [hb, hH]
  have hz : |(0 : ℝ)| ≤ 2*H := by rw [abs_zero]; positivity
  rcases le_total ((k : ℝ)*0) (k*b) with hk | hk
  · have he := h k 0 b hz hb' hk
    rw [show 4 * (k : ℝ) * (0-b) = -4 * k * b by ring, norm_sub_rev] at he
    exact he.trans (le_mul_of_one_le_left hε (Real.one_le_exp_iff.mpr (by positivity)))
  have he := h k b 0 hb' hz hk
  rw [sub_zero] at he
  have hp : -4 * (k : ℝ) * b ≤ 4 * |(k : ℝ)| * H := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hi : (exp (-4 * (k : ℝ) * b) : ℂ) * exp (4 * (k : ℝ) * b) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -4 * (k : ℝ) * b + 4 * k * b = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have ht := mul_le_mul (Real.exp_le_exp.mpr hp) he (norm_nonneg _) (Real.exp_pos _).le
  rw [← abs_of_pos (Real.exp_pos (-4 * (k : ℝ) * b)), ← Real.norm_eq_abs,
    ← Complex.norm_real, ← norm_mul, mul_sub, ← mul_assoc, hi, one_mul] at ht
  exact ht

theorem signed_height (hH : 0 ≤ H) (k : ℤ) :
    ∃ a : ℝ, |a| = H ∧ (k : ℝ) * a = -|(k : ℝ)| * H := by
  rcases le_total 0 (k : ℝ) with hk | hk
  · exact ⟨-H, by rw [abs_neg, abs_of_nonneg hH], by rw [abs_of_nonneg hk, neg_mul, mul_neg]⟩
  exact ⟨H, abs_of_nonneg hH, by rw [abs_of_nonpos hk, neg_neg]⟩

theorem Transfer.high (h : Transfer F H ε) (hb : |b| ≤ H)
    {M : ℝ} (ht : ∀ a, |a| = 2*H → ∀ x, ‖row F a x‖ ≤ M) (k : ℤ) :
    ‖coeff (row F b) k‖ ≤ ε + exp (-(4 * |(k : ℝ)| * H)) * M := by
  have hH := (abs_nonneg _).trans hb
  obtain ⟨a, ha, he⟩ := signed_height (show 0 ≤ 2*H by positivity) k
  have hu : -(|(k : ℝ)| * H) ≤ (k : ℝ) * b := by
    apply neg_le.mp
    exact (neg_le_abs _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
  have hi := mul_nonneg (abs_nonneg (k : ℝ)) hH
  have hk : (k : ℝ)*a ≤ k*b := by linarith only [hi, he, hu]
  have hp : 4 * (k : ℝ) * (a-b) ≤ -(4 * |(k : ℝ)| * H) := by linarith only [he, hu]
  have hs := h k a b ha.le (by linarith only [hH, hb]) hk
  rw [norm_sub_rev] at hs
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hs ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hp) (coeff_bound _ (ht a ha) k)
    (norm_nonneg _) (Real.exp_pos _).le

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
