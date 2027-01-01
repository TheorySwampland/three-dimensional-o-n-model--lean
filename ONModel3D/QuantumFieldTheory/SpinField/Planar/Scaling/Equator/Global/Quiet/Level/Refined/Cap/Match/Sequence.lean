module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the norm budget at the reciprocal of the error. The
resulting preparations have uniformly bounded quarter vectors and a
common logarithmic approximation rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match

open Filter Real Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Quarter (Pairs test)
open Cap.Row (self)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {F : H → ℝ}
    {C k R : ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

open Refined.Transfer (Fit)
variable [Nontrivial H]

theorem fit (h : Quarter.Square B Ω x C) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hC : 0 ≤ C) (hk : 1 ≤ k) (hc : C ≤ k) :
    ∃ Y, Fit B Ω x k Y ∧ ‖Y‖ * ‖x-Y Ω‖ ≤ 4*(C+1) := by
  let R := (C+1)*exp k
  have hs : 2 ≤ exp k := by linarith only [hk,add_one_le_exp k]
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left hC) (by linarith only [hs])
  have ht : exp (-k)*R = C+1 := by
    rw [show R = (C+1)*exp k from rfl,mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]
  obtain ⟨Z,hZ,hn,he⟩ := h.prepare hx hΩ hR (exp_pos (-k))
    (by rw [mul_assoc,ht]; linarith only [hC]) hC
  have hh : 1/2 ≤ ‖Z Ω‖ := by
    linarith only [hx,norm_le_norm_sub_add x (Z Ω),he,Transfer.neg_bound hk]
  have hp : 0 < ‖Z Ω‖ := by linarith only [hh]
  let z := (‖Z Ω‖:ℂ)⁻¹
  have hz : ‖z‖ ≤ 2 := by
    rw [show z = (‖Z Ω‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg hp.le,← one_div,div_le_iff₀ hp]
    linarith only [hh]
  have hm : ‖z • Z‖ ≤ 2*R := by
    rw [norm_smul]
    exact mul_le_mul hz hn (norm_nonneg _) zero_le_two
  have hu : ‖x - (z • Z) Ω‖ ≤ 2*exp (-k) :=
    (Strong.Hinge.direction_error hx (norm_pos_iff.mp hp)).trans
      (mul_le_mul_of_nonneg_left he zero_le_two)
  refine ⟨z • Z,⟨B.commutant.toStarSubalgebra.smul_mem hZ _,hm.trans ?_,
    Read.Mix.norm_direction (norm_pos_iff.mp hp),hu⟩,?_⟩
  · rw [show 3*k = k+(k+k) by ring,exp_add,exp_add]
    exact mul_le_mul hs (mul_le_mul_of_nonneg_right
      (by linarith only [hc,add_one_le_exp k]) (exp_pos _).le) (zero_le_one.trans hR) (exp_pos _).le
  exact (mul_le_mul hm hu (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← ht]; ring)

theorem sequence (h : Pairs u v x a 1) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) :
    ∃ (V : ℕ → H →L[ℂ] H) (k C D : ℝ), (∀ n : ℕ, Fit B Ω x (k+n) (V n) ∧
      Prepares B Ω (V n Ω) C ∧ ‖Gap.start u v (V n)‖ ≤ D) ∧
      Tendsto (fun n => V n Ω) atTop (𝓝 x) := by
  let C := 2*‖a‖
  have hC : 0 ≤ C := by unfold C; positivity
  have q := h.square le_rfl le_rfl
  let k := C+1
  have hu (n : ℕ) : k ≤ k+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  choose V hV hm using fun n => fit q hΩ hx hC
    ((le_add_of_nonneg_left hC).trans (hu n)) ((le_add_of_nonneg_right zero_le_one).trans (hu n))
  refine ⟨V,k,7+C,‖a‖+2*(4*(C+1)),fun n => ⟨hV n,
    Transfer.prepare q hΩ hx hC (hV n),bound h (hV n).remote (hm n)⟩,?_⟩
  have ht : Tendsto (fun n : ℕ => exp (-(k+n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_left _ k tendsto_natCast_atTop_atTop))
  have hz : Tendsto (fun n : ℕ => 2*exp (-(k+n))) atTop (𝓝 0) := by simpa using ht.const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun n => ?_) hz)
  rw [norm_sub_rev]
  exact (hV n).error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Match
end
