module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quadratic upper bound for the gain of a sum and continuity
at nonzero vectors. Both hold uniformly in the two algebras, with
continuity asserted separately for each fixed finite test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open Filter Real
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : H} {s : ℕ → H}

theorem direction_tendsto (hx : x ≠ 0) (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n => direction (s n)) atTop (𝓝 (direction x)) :=
  (((Complex.continuous_ofReal.tendsto _).comp hs.norm).inv₀
    (by exact_mod_cast norm_ne_zero_iff.mpr hx)).smul hs

theorem pair_sum (x y : H) (a : H →L[ℂ] H) :
    expect (x+y) a + expect (x-y) a =
      expect ((↑(√2) : ℂ) • x) a + expect ((↑(√2) : ℂ) • y) a := by
  have ht : (↑(√2) : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (show (0:ℝ) ≤ 2 from zero_le_two)
  rw [expect_smul,expect_smul,ht]
  simp only [expect_apply,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

variable [CompleteSpace H] {F P Q : VonNeumannAlgebra H}

theorem value_tendsto (hf : Factor F) (hp : Apart F P) (hx : x ≠ 0)
    (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n => value F P (s n)) atTop (𝓝 (value F P x)) := by
  classical
  let v (n : ℕ) := if s n = 0 then direction x else direction (s n)
  have hv : (fun n => direction (s n)) =ᶠ[atTop] v :=
    (hs.eventually_ne hx).mono fun _ hn => (ite_eq_right hn).symm
  have hn (n : ℕ) : ‖v n‖ = 1 := by
    unfold v
    split
    · exact norm_direction hx
    next h => exact norm_direction h
  have ht := hf.mutual_tendsto (norm_direction hx) hp ((direction_tendsto hx hs).congr' hv) hn
  exact ((hs.norm.pow 2).mul ht).congr' (hv.symm.mono fun n h =>
    congrArg (fun z => ‖s n‖^2 * mutualInfo z F P) h)

theorem gain_tendsto (hf : Factor F) (hpq : P ≤ Q) (hfq : Apart F Q) (hx : x ≠ 0)
    (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n => gain F P Q (s n)) atTop (𝓝 (gain F P Q x)) :=
  (value_tendsto hf hfq hx hs).sub (value_tendsto hf (hfq.mono le_rfl hpq) hx hs)

theorem gain_add_le [Nontrivial H] (hf : Factor F) (hp : Approximable P) (hq : Approximable Q)
    (hpq : P ≤ Q) (hfq : Apart F Q) (x y : H) :
    gain F P Q (x+y) ≤ 2*(gain F P Q x + gain F P Q y) + 16*(‖x‖^2+‖y‖^2) := by
  have h := gain_pair_le hf hp hq hpq hfq (fun a _ => pair_sum x y a)
  have ht : 0 < √2 := sqrt_pos.mpr two_pos
  rw [gain_smul _ _ _ ht,gain_smul _ _ _ ht,sq_sqrt zero_le_two,
    norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.le] at h
  have he : √2 * ‖x‖ * (√2 * ‖y‖) = 2*‖x‖*‖y‖ := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt zero_le_two,mul_assoc]
  rw [he] at h
  linarith only [h,gain_nonneg hf hpq hfq (x-y),two_mul_le_add_sq ‖x‖ ‖y‖,
    two_mul_le_add_sq ‖x+y‖ ‖x-y‖,parallelogram_law_with_norm (𝕜 := ℂ) x y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end
