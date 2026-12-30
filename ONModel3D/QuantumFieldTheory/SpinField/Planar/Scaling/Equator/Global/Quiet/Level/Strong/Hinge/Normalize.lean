module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Measurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized exterior approximation is itself prepared, at a
fixed multiple of the original cost. At scales below the cutoff use
the original approximation, and above it use the new vector exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Read Read.Mix
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P Q X : VonNeumannAlgebra H} {Ω x y : H}
    {A B C D s t : ℝ} {Y : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem direction_error (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    ‖x - direction y‖ ≤ 2*‖x-y‖ := by
  have hu : (‖y‖ : ℂ) • direction y = y := by
    unfold direction
    exact smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hy)) y
  have he : y - direction y = ((‖y‖ : ℂ)-1) • direction y := by rw [sub_smul,hu,one_smul]
  have hi : ‖y-direction y‖ ≤ ‖x-y‖ := by
    rw [he,norm_smul,norm_direction hy,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,← hx,Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev _ _)
  exact (norm_sub_le_norm_sub_add_norm_sub x y (direction y)).trans
    ((add_le_add le_rfl hi).trans_eq (two_mul _).symm)

private theorem shifted_fit (h : SlitFit M Ω x A 2 s Y)
    (hs : 1 ≤ s) (ht : 2*s ≤ t) (ha : 1 ≤ A)
    (hs' : 1/2 ≤ ‖Y Ω‖) :
    ∃ Z, SlitFit M Ω (direction (Y Ω)) (100000*A) 2 t Z := by
  have hp := zero_lt_one.trans_le hs
  let z : ℂ := (‖Y Ω‖ : ℂ)⁻¹
  refine ⟨z • Y,M.commutant.toStarSubalgebra.smul_mem h.remote z,?_,?_⟩
  · have hz : ‖z‖ ≤ 2 := by
      unfold z
      rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      rw [← one_div,div_le_iff₀ (by linarith only [hs'] : 0 < ‖Y Ω‖)]
      linarith only [hs']
    have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    rw [norm_smul]
    refine (mul_le_mul (hz.trans he) h.norm (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ 2*s) ht 16
    rw [mul_pow] at hu
    linarith only [hu,one_le_pow₀ hs (n := 16)]
  change t^15 * ‖direction (Y Ω) - direction (Y Ω)‖ ≤ _
  rw [sub_self,norm_zero,mul_zero]
  linarith only [ha]

private theorem old_fit (h : SlitPrepared M Ω x A) (hx : ‖x‖ = 1)
    (hy : SlitFit M Ω x A 2 s Y) (hn : Y Ω ≠ 0) (ht : 1 ≤ t) (he : t ≤ 2*s) :
    ∃ Z, SlitFit M Ω (direction (Y Ω)) (100000*A) 2 t Z := by
  obtain ⟨Z,hZ⟩ := h.at_scale t ht
  refine ⟨Z,hZ.remote,hZ.norm,?_⟩
  have hu := zero_le_one.trans ht
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (direction (Y Ω)) x (Z Ω)
  rw [norm_sub_rev (direction (Y Ω)) x] at h₁
  have h₂ := h₁.trans (add_le_add (direction_error hx hn) le_rfl)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu he 15) (norm_nonneg (x-Y Ω))
  rw [mul_pow] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₂ (pow_nonneg hu 15),h₃,hy.error,hZ.error,h.one]

theorem normalized (h : SlitPrepared M Ω x A) (hx : ‖x‖ = 1) (hs : 1 ≤ s)
    (hy : SlitFit M Ω x A 2 s Y) (hh : 1/2 ≤ ‖Y Ω‖) :
    SlitPrepared M Ω (direction (Y Ω)) (100000*A) := by
  refine ⟨by linarith only [h.one],fun t ht => ?_⟩
  rcases le_total t (2*s) with he|he
  · exact old_fit h hx hy (norm_pos_iff.mp (by linarith only [hh])) ht he
  exact shifted_fit hy hs he h.one hh

theorem relax (h : SlitPrepared M Ω x A) : SlitPrepared M Ω x (100000*A) := by
  refine ⟨by linarith only [h.one],fun s hs => ?_⟩
  obtain ⟨Y,hy⟩ := h.at_scale s hs
  exact ⟨Y,hy.remote,hy.norm,hy.error.trans (by linarith only [h.one])⟩

theorem close (h : SlitFit M Ω x A 2 s Y) (hx : ‖x‖ = 1) (hs : 1 ≤ s)
    (ha : 2*A ≤ s^7) :
    1/2 ≤ ‖Y Ω‖ ∧ ‖x-direction (Y Ω)‖ ≤ (s⁻¹)^8 := by
  have hp := zero_lt_one.trans_le hs
  have hu : s^8 * (2*‖x-Y Ω‖) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 7)
    linarith only [ha,h.error]
  have hi := (le_mul_of_one_le_left (by positivity : 0 ≤ 2*‖x-Y Ω‖)
    (one_le_pow₀ hs (n := 8))).trans hu
  have hh := norm_le_norm_sub_add x (Y Ω)
  have he : 1/2 ≤ ‖Y Ω‖ := by linarith only [hi,hh,hx]
  refine ⟨he,(direction_error hx (norm_pos_iff.mp (by linarith only [he]))).trans ?_⟩
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity : 0 < s^8),mul_comm]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
