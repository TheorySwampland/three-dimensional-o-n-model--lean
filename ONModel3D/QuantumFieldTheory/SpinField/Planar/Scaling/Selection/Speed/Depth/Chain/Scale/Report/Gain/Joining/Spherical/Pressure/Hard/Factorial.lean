module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancel the factorial against the true packing estimate, after summing
all color assignments at the same points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Filter MeasureTheory Finset
open Atlas (Cell Resolution)
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel)
open Letter.Period.Magnetic
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {A α σ B C t : ℝ} {n : ℕ} {K : Kernel 2} {f : SpinTest 2}

def cost (C α : ℝ) := 2*C * Packing.rate packingCost α

theorem cost_pos (hC : 0 < C) (hu : 2*α < 3) : 0 < cost C α :=
  mul_pos (mul_pos two_pos hC) (Packing.rate_pos packingCost_nonneg hu)

private theorem order (hα : 0 ≤ α) (hu : 2*α < 3) (n : ℕ) :
    (∫ x : Config 2 n, cover α x) ≤ Packing.rate packingCost α^n * (n.factorial:ℝ) := by
  have hp := Packing.rate_pos packingCost_nonneg hu
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine (integral_bound hα hu n).2.trans <|
    mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp.le n)
  exact (Real.rpow_le_rpow_of_exponent_le hf (by linarith : α/3 ≤ 1)).trans_eq (Real.rpow_one _)

theorem coefficient (hα : 0 ≤ α) (hu : 2*α < 3) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (a : (Fin n → Fin 2) → Config 2 n → ℝ)
    (h : ∀ c, ∀ᵐ x, |a c x| ≤ B*C^n * cover α x) :
    |(n.factorial:ℝ)⁻¹ * ∑ c, ∫ x, a c x| ≤ B * (cost C α)^n := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rw [abs_mul,abs_of_pos (inv_pos.mpr hf),inv_mul_le_iff₀ hf]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hi := (integral_bound hα hu n).1.const_mul (B*C^n)
  refine le_trans (sum_le_sum (s := univ) (f := fun c => |∫ x, a c x|)
    (g := fun _ => B*C^n * (Packing.rate packingCost α^n * (n.factorial:ℝ))) ?_) ?_
  · intro c _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans ?_
    · exact h c
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (order hα hu n) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,cost,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem larger (hs : 0 ≤ σ) {x : Config 2 n} (hx : Function.Injective x) :
    cover α x ≤ cover (α+σ) x := by
  rw [trade α σ hx]
  refine mul_le_of_le_one_left (cover_nonneg ..) ?_
  exact prod_le_one₀ (fun j _ => Real.rpow_nonneg (nearest_nonneg x j) _)
    (fun j _ => Real.rpow_le_one (nearest_nonneg x j) (nearest_upper x j) hs)

def masked (s : Resolution) (N : ℕ) (A : ℝ) (K : Kernel 2) (f : SpinTest 2) (n : ℕ) :=
  ∑ c : Fin n → Fin 2, ∫ x, mask s N A x * Moment.density K (fun _ => f) c x

def polynomial (s : Resolution) (N : ℕ) (A : ℝ) (K : Kernel 2) (f : SpinTest 2) :=
  ∑' n, (n.factorial:ℝ)⁻¹ * masked s N A K f n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
