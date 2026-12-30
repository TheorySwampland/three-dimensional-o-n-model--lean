module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The variational limit with unnormalized initial data. A scalar
shift of each perturbation contributes the logarithm of the squared
norm to relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Filter MeasureTheory Set
open NormedSpace (normalize norm_normalize)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def charge (B : H →L[ℂ] H) (x : H) : ℝ := (⟪x,B x⟫_ℂ).re

theorem charge_normalize (B : H →L[ℂ] H) (x : H) :
    charge B (normalize x) = charge B x / ‖x‖^2 := by
  rw [NormedSpace.normalize,← coe_smul,charge,charge,map_smul,inner_smul_left,inner_smul_right,
    conj_ofReal,re_ofReal_mul,re_ofReal_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem shifted_charge (V : ℂ → H →L[ℂ] H) (a : ℝ) {x : H} (hx : ‖x‖ = 1) :
    charge (shiftedOrbit (fun z => -V z) a 0) x = a - charge (V 0) x := by
  rw [charge,charge,shiftedOrbit,add_apply,_root_.smul_apply,one_apply_eq_self,
    show (-V 0) x = -V 0 x from rfl,inner_add_right,inner_neg_right,inner_smul_right,
    add_re,neg_re,re_ofReal_mul,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x,
    hx,one_pow,mul_one,sub_eq_add_neg,add_comm]

variable {ζ : H} {V A W : ℕ → ℂ → H →L[ℂ] H} {d b : ℝ}

private theorem shifted_limit {y : ℕ → H} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (Real.log ‖ζ‖ / Real.pi)))
    (hz : ζ ≠ 0) (hy : Tendsto y atTop (𝓝 ζ)) (hn : ∀ n, y n ≠ 0)
    (hd : Tendsto (fun n => charge (V n 0) (y n)) atTop (𝓝 d)) :
    Tendsto (fun n => -(2 * Real.pi *
      charge (shiftedOrbit (fun z => -V n z) (a n) 0) (normalize (y n)))) atTop
      (𝓝 (2 * Real.pi * (d / ‖ζ‖^2) - 2 * Real.log ‖ζ‖)) := by
  have h := ((ha.sub (hd.div (hy.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)))).const_mul (2 * Real.pi)).neg
  have he : -(2 * Real.pi * (Real.log ‖ζ‖ / Real.pi - d / ‖ζ‖^2)) =
      2 * Real.pi * (d / ‖ζ‖^2) - 2 * Real.log ‖ζ‖ := by
    rw [mul_sub,mul_assoc 2 Real.pi (Real.log ‖ζ‖ / Real.pi),mul_div_cancel₀ _ Real.pi_ne_zero]
    ring
  rw [he] at h
  exact h.congr fun n => by rw [shifted_charge _ _ (norm_normalize (hn n)),charge_normalize,Pi.div_apply]

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

theorem relative_unnormalized
    (T : ∀ n, Twist h h' (fun z => -V n z) (A n) (W n)) (hΩ : ‖Ω‖ = 1) (hz : ζ ≠ 0)
    (hy : Tendsto (fun n => A n (Real.pi * I) Ω) atTop (𝓝 ζ))
    (h₁ : Tendsto (fun n => charge (V n 0) (A n (Real.pi * I) Ω)) atTop (𝓝 d))
    (h₂ : Tendsto (fun n => charge (V n 0) ζ) atTop (𝓝 d))
    (h₃ : Tendsto (fun n => charge (V n 0) Ω) atTop (𝓝 b)) :
    IntegrableOn (integrand (score M (expect (normalize ζ)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (normalize ζ)) (expect Ω) =
        2 * Real.pi * (d / ‖ζ‖^2) - 2 * Real.log ‖ζ‖ := by
  let y := fun n => A n (Real.pi * I) Ω
  let a := fun n => Real.log ‖y n‖ / Real.pi
  have hn (n : ℕ) : y n ≠ 0 := (T n).vector_ne_zero hΩ _
  have ha : Tendsto a atTop (𝓝 (Real.log ‖ζ‖ / Real.pi)) :=
    (hy.norm.log (norm_ne_zero_iff.mpr hz)).div_const _
  obtain ⟨C,hC⟩ := ((ha.sub h₃).const_mul (2 * Real.pi)).bddAbove_range
  have he (n : ℕ) :
      shiftedCocycle (A n) (a n) (Real.pi * I) Ω = normalize (y n) :=
    shifted_normalize (A n) (hn n)
  refine relative_of_limit (C := C) (fun n => (T n).scalar (a n)) hΩ ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [he]
    exact norm_normalize (hn n)
  · exact (((hy.norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul hy)).congr fun n => (he n).symm
  · simp_rw [he]
    exact shifted_limit ha hz hy hn h₁
  · exact shifted_limit (y := fun _ => ζ) ha hz tendsto_const_nhds (fun _ => hz) h₂
  · intro n
    change 2 * Real.pi * charge (shiftedOrbit (fun z => -V n z) (a n) 0) Ω ≤ C
    rw [shifted_charge _ _ hΩ]
    exact hC ⟨n,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
