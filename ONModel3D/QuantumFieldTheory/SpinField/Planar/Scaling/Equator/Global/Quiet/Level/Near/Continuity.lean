module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Unitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative continuity bound for the relative entropy of
prepared states on an approximable algebra. An alignment in the
commutant converts a distance of restrictions into a vector error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Real
open Corner.Mix (reading reading_unit reading_smul reading_nonneg label_bound)
open Corner.Approx (Controlled decompose)
open Read (SlitPrepared slit_prepared)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable expect expect_apply)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y Ω : H} {A C t : ℝ}

private theorem unit_control (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (h : SlitPrepared M Ω x A) (hx : ‖x‖ = 1) :
    Controlled M x Ω (234000000*A^2) := by
  simpa only [one_pow,div_one] using control hm hΩ h.relax (s := 1) le_rfl
    (by rw [one_pow,one_mul,hx]; exact h.one)

private theorem diff_control (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (h : SlitPrepared M Ω x A) (g : SlitPrepared M Ω y A)
    (ht : 0 < t) (ht' : t ≤ 1) (he : ‖x-y‖ ≤ t^15) :
    Controlled M (x-y) Ω (936000000*A^2*t^6) := by
  have hd := h.sub g
  have hh : t⁻¹^15 * ‖x-y‖ ≤ 2*A := by
    rw [inv_pow]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t^15)⁻¹)).trans
      ((inv_mul_cancel₀ (pow_pos ht _).ne').trans_le hd.one)
  refine (control hm hΩ hd ((one_le_inv₀ ht).mpr ht') hh).weaken ?_
  rw [inv_pow,div_inv_eq_mul]
  exact le_of_eq (by ring)

private theorem budget_difference (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (h : SlitPrepared M Ω x A) (g : SlitPrepared M Ω y A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : 0 < t) (ht' : t ≤ 1) (he : ‖x-y‖ ≤ t^15) :
    Corner.Mix.reading M x Ω - Corner.Mix.reading M y Ω ≤ 5000000000*A^2*t := by
  let w := (t:ℂ) • y - ((t⁻¹:ℝ):ℂ) • (x-y)
  have h₁ := unit_control hm hΩ h hx
  have h₂ := unit_control hm hΩ g hy
  have h₃ := diff_control hm hΩ h g ht ht' he
  have hw := (h₂.smul ht).sub (h₃.smul (inv_pos.mpr ht)) hm hΩ
  have hn : ‖w‖ ≤ t+t := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (inv_pos.mpr ht).le,hy,mul_one]
    apply add_le_add le_rfl
    rw [inv_mul_le_iff₀ ht,← sq]
    exact he.trans (pow_le_pow_of_le_one ht.le ht' (by decide : 2 ≤ 15))
  have h₄ := decompose M y (x-y) ht
  rw [show y+(x-y) = x by abel] at h₄
  have hr := Real.sqrt_pos.mpr (by positivity : 0 < 1+t^2)
  have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1+(t⁻¹)^2)
  have h₅ := h₄.balance hm hΩ (h₁.limit hΩ).1 (hw.limit hΩ).1
    ((h₂.limit hΩ).1.smul hr) ((h₃.limit hΩ).1.smul hs)
  rw [reading_smul _ _ _ hr,reading_smul _ _ _ hs,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at h₅
  have h₆ := (label_bound M x w).2
  rw [hx,mul_one] at h₆
  have h₇ := mul_le_mul_of_nonneg_left (h₂.limit hΩ).2 (sq_nonneg t)
  have h₈ := mul_le_mul_of_nonneg_left (h₃.limit hΩ).2 (by positivity : 0 ≤ 1+(t⁻¹)^2)
  have hf : (1+(t⁻¹)^2) * (2*(936000000*A^2*t^6)) =
      1872000000*A^2 * (t^6+t^4) := by field_simp; ring
  rw [hf] at h₈
  have hi (n : ℕ) (hn : n ≠ 0) := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one ht.le ht' hn) (sq_nonneg A)
  have hj := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := 2)) ht.le
  have hk := (label_bound M ((Real.sqrt (1+t^2):ℂ) • y)
    ((Real.sqrt (1+(t⁻¹)^2):ℂ) • (x-y))).1
  linarith only [h₅,h₆,hn,h₇,h₈,hi 6 (by decide),hi 4 (by decide),hi 2 (by decide),hj,hk,
    reading_nonneg M w hΩ,mul_nonneg (sq_nonneg A) ht.le]

private theorem moved {u : unitary (H →L[ℂ] H)} (hu : u.val ∈ M.commutant) (y Ω : H) :
    relative M (expect (u.val y)) (expect Ω) = relative M (expect y) (expect Ω) := by
  have he (a) (ha : a ∈ M) : expect (u.val y) a = expect y a := by
    have hc : a (u.val y) = u.val (a y) := DFunLike.congr_fun
      (VonNeumannAlgebra.mem_commutant_iff.mp hu a ha) y
    rw [expect_apply,expect_apply,hc,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,
      (Unitary.mem_iff.mp u.property).1,one_apply_eq_self]
  have h : score M (expect (u.val y)) (expect Ω) = score M (expect y) (expect Ω) := by
    funext t
    unfold score
    apply iSup_congr
    intro a
    rw [he _ a.property,he _ (mul_mem (star_mem a.property) a.property)]
  rw [relative,relative,h]

theorem relative_close (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (h : Prepares M Ω x C) (g : Prepares M Ω y C) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1)
    (he : Read.Align.Close M x y (t^30/8)) :
    |relative M (expect x) (expect Ω) - relative M (expect y) (expect Ω)| ≤
      5000000000*(1+18*C)^2*t := by
  obtain ⟨u,hu,hs⟩ := Read.exists_unitary hx hy (by positivity : 0 < t^30/8) he
  have he' : ‖x-u.val y‖ ≤ t^15 := le_of_sq_le_sq (hs.trans_eq (by ring)) (by positivity)
  have hu' := (Unitary.norm_map u y).trans hy
  have h₁ := slit_prepared hC h
  have h₂ := (slit_prepared hC g).move hu
  have h₃ := budget_difference hm hΩ h₁ h₂ hx hu' ht ht' he'
  have h₄ := budget_difference hm hΩ h₂ h₁ hu' hx ht ht' ((norm_sub_rev _ _).trans_le he')
  rw [reading_unit hx,reading_unit hu',Corner.Linear.cost,Corner.Linear.cost,moved hu] at h₃ h₄
  exact abs_sub_le_iff.mpr ⟨h₃,h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
