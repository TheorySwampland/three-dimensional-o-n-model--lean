module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Head
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The prepared vectors with arbitrary preparation constant form a complex linear subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

theorem mono (h : Rate P x Ω) (hi : B ≤ P) : Rate B x Ω := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨Y,hY,h₁,h₂⟩ := h _ hn
  exact ⟨Y,anti hi hY,h₁,h₂⟩

theorem rate {C : ℝ} (h : Prepares P Ω x C) : Rate P x Ω := by
  let D := max 1 C
  have hd : 1 ≤ D := le_max_left ..
  refine ⟨D,zero_lt_one.trans_le hd,fun n hn => ?_⟩
  obtain ⟨Y,hY,h₁,h₂⟩ := h.mono le_rfl (show C ≤ D from le_max_right ..) n hn
  exact ⟨Y,hY,h₁.trans (exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) hd)),h₂⟩

theorem vacuum (hΩ : ‖Ω‖ = 1) (M : VonNeumannAlgebra H) : Rate M Ω Ω := by
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  refine ⟨1,one_pos,fun n hn => ⟨1,one_mem _,?_,?_⟩⟩
  · rw [CStarRing.norm_one]
    exact one_le_exp (by positivity)
  have hh := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  rw [one_apply_eq_self,sub_self,norm_zero]
  positivity

theorem add (h : Rate P x Ω) (h' : Rate P y Ω) : Rate P (x+y) Ω := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨C+D+1,by positivity,fun n hn => ?_⟩
  obtain ⟨Y,hY,h₁,h₂⟩ := h _ hn
  obtain ⟨Z,hZ,h₃,h₄⟩ := h' _ hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg hp
  refine ⟨Y+Z,add_mem hY hZ,?_,?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
    rw [add_mul (C+D),one_mul,exp_add]
    have ht : 2 ≤ exp n := by linarith only [hp,add_one_le_exp (n:ℝ)]
    have hh : exp (C*n) ≤ exp ((C+D)*n) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
    have hu : exp (D*n) ≤ exp ((C+D)*n) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
    linarith only [hh,hu,mul_le_mul_of_nonneg_left ht (exp_pos ((C+D)*n)).le]
  rw [_root_.add_apply,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₂ h₄).trans ?_)
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)

theorem smul (h : Rate P x Ω) (a : ℂ) : Rate P (a • x) Ω := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C+‖a‖+‖a‖*C,by positivity,fun n hn => ?_⟩
  obtain ⟨Y,hY,h₁,h₂⟩ := h _ hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg hp
  refine ⟨a • Y,P.commutant.toStarSubalgebra.smul_mem hY _,?_,?_⟩
  · rw [norm_smul]
    have he : ‖a‖ ≤ exp ‖a‖ := by linarith only [add_one_le_exp ‖a‖]
    refine (mul_le_mul he h₁ (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [le_mul_of_one_le_right (norm_nonneg a) hp,
      show 0 ≤ ‖a‖*C*n by positivity]
  rw [_root_.smul_apply,← smul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (by positivity)) (by positivity)

theorem sub (h : Rate P x Ω) (h' : Rate P y Ω) : Rate P (x-y) Ω := by
  simpa [sub_eq_add_neg] using add h (smul h' (-1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
