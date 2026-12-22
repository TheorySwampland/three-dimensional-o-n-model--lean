module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single random change of coordinates of `height/normal.md` (1).
The deterministic estimates hold simultaneously for the whole coefficient
cube, including its boundary. The ambient norm is Euclidean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Entry := Set.Icc (-1 : ℝ) 1
abbrev Coeff := Fin 3 → Fin 3 → Entry × Entry

/-- One sine and cosine pair. -/
def term (a : Entry × Entry) (t : ℝ) : ℝ :=
  a.1.val * Real.sin t + a.2.val * Real.cos t

/-- The displacement vector at unit length and unit amplitude. -/
def field (c : Coeff) (x : Space) : Space :=
  WithLp.toLp 2 fun i => ∑ j, term (c i j) (x j)

/-- The new coordinate is inserted *inside* the old height function. -/
def phi (c : Coeff) (θ d : ℝ) (x : Space) : Space :=
  x + (θ * d) • field c (d⁻¹ • x)

theorem abs_coord_le (x : Space) (i : Fin 3) : |x i| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x i)

theorem norm_le_of_coord {x : Space} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ 2 * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, r ^ 2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = 3 * r ^ 2 := by simp
    _ ≤ _ := by nlinarith only [sq_nonneg r]

theorem abs_entry_mul_le (a : Entry) (z : ℝ) : |a.val * z| ≤ |z| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg z) (abs_le.mpr a.property)

theorem abs_term_le (a : Entry × Entry) (t : ℝ) : |term a t| ≤ 2 := by
  refine (abs_add_le _ _).trans ?_
  have hs := (abs_entry_mul_le a.1 _).trans (Real.abs_sin_le_one t)
  have hc := (abs_entry_mul_le a.2 _).trans (Real.abs_cos_le_one t)
  exact (add_le_add hs hc).trans_eq (one_add_one_eq_two)

theorem abs_term_sub_le (a : Entry × Entry) (t u : ℝ) :
    |term a t - term a u| ≤ 2 * |t - u| := by
  rw [term, term, add_sub_add_comm, ← mul_sub, ← mul_sub, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_entry_mul_le a.1 _).trans (Real.abs_sin_sub_sin_le _ _))
    ((abs_entry_mul_le a.2 _).trans (Real.abs_cos_sub_cos_le _ _)))

theorem norm_field_le (c : Coeff) (x : Space) : ‖field c x‖ ≤ 12 := by
  suffices ‖field c x‖ ≤ 2 * 6 by norm_num at this; exact this
  refine norm_le_of_coord (by norm_num) fun i => ?_
  change |∑ j, term (c i j) (x j)| ≤ 6
  calc
    _ ≤ ∑ _j : Fin 3, (2 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_term_le _ _)
    _ = _ := by norm_num

theorem norm_field_sub_le (c : Coeff) (x y : Space) :
    ‖field c x - field c y‖ ≤ 12 * ‖x - y‖ := by
  rw [show (12 : ℝ) * ‖x - y‖ = 2 * (6 * ‖x - y‖) by ring]
  refine norm_le_of_coord (by positivity) fun i => ?_
  change |(∑ j, term (c i j) (x j)) - ∑ j, term (c i j) (y j)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _j : Fin 3, 2 * ‖x - y‖ := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (abs_term_sub_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (abs_coord_le (x - y) j) zero_le_two))
    _ = _ := by simp; ring

variable {θ d : ℝ}

theorem norm_phi_sub_le (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x : Space) :
    ‖phi c θ d x - x‖ ≤ 12 * θ * d := by
  rw [phi, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hθ hd.le)]
  exact (mul_le_mul_of_nonneg_left (norm_field_le _ _) (mul_nonneg hθ hd.le)).trans_eq
    (by ring)

theorem norm_phi_error_le (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x y : Space) :
    ‖(phi c θ d x - phi c θ d y) - (x - y)‖ ≤ 12 * θ * ‖x - y‖ := by
  rw [phi, phi, add_sub_add_comm, add_sub_cancel_left, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ hd.le)]
  refine (mul_le_mul_of_nonneg_left (norm_field_sub_le _ _ _) (mul_nonneg hθ hd.le)).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  field_simp

theorem norm_phi_lipschitz (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x y : Space) :
    ‖phi c θ d x - phi c θ d y‖ ≤ (1 + 12 * θ) * ‖x - y‖ := by
  have h := norm_sub_norm_le (phi c θ d x - phi c θ d y) (x - y)
  linarith only [h.trans (norm_phi_error_le c hθ hd x y)]

theorem norm_phi_lower (c : Coeff) (hθ : 0 ≤ θ) (hd : 0 < d) (x y : Space) :
    (1 - 12 * θ) * ‖x - y‖ ≤ ‖phi c θ d x - phi c θ d y‖ := by
  have h := norm_sub_norm_le (x - y) (phi c θ d x - phi c θ d y)
  rw [norm_sub_rev (x - y) (phi c θ d x - phi c θ d y)] at h
  linarith only [h.trans (norm_phi_error_le c hθ hd x y)]

theorem continuous_phi (θ d : ℝ) :
    Continuous fun p : Coeff × Space => phi p.1 θ d p.2 := by
  unfold phi field
  refine continuous_snd.add (Continuous.const_smul ?_ (θ * d))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  simp only [term, PiLp.smul_apply, smul_eq_mul]
  fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
