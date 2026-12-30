module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Radius
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass the radius estimates through an exponential budget in the
graph size. Splitting the exponent by degree keeps the coarse loss
independent of the final degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open WordJet Finset
open scoped Classical
open PowerSeries Real

namespace Program

variable {α β : Type} {P : Program α β} {k j : ℕ} {M K H Λ ε : ℝ}
    {f g : Slot α β → Direction}

def Paid (P : Program α β) (Λ K H : ℝ) : Prop :=
  ∃ n V, P.Budget n V ∧ V*K^(n+1) ≤ exp (H*Λ)

def gain (k j : ℕ) (ε : ℝ) := exp (ε/(k+1:ℝ) * j)

theorem gain_one (hε : 0 ≤ ε) (k j : ℕ) : 1 ≤ gain k j ε :=
  one_le_exp_iff.mpr (by positivity)

theorem gain_power (hε : 0 ≤ ε) (k j : ℕ) : gain k j ε ^ k ≤ exp (ε*j) := by
  rw [gain,← exp_natCast_mul,exp_le_exp,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hε]

theorem Paid.coarse (h : P.Paid Λ (2*K) H) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hs : P.Sized f k K (M * gain k j ε)) :
    |coeff k (P.finish C f)| ≤ M^k * exp (H*Λ + ε*j) := by
  obtain ⟨n,V,hb,hv⟩ := h
  refine (Program.coarse hb hK (one_le_mul_of_one_le_of_one_le hM (gain_one hε k j)) hs).trans ?_
  rw [mul_pow,exp_add,mul_assoc,mul_comm (exp (H*Λ))]
  have hp := P.variation_nonneg.trans hb.signed
  exact mul_le_mul_of_nonneg_left (mul_le_mul (gain_power hε k j) hv
    (mul_nonneg hp (pow_nonneg (by linarith only [hK]) _)) (exp_pos _).le)
    (pow_nonneg (zero_le_one.trans hM) _)

theorem Paid.successive (h : P.Paid Λ (2*(2*K)) H) (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hf : P.Sized f k K (gain k j ε)) (hg : P.Sized g k K (gain k j ε))
    (hd : ∀ i, ∀ t ∈ P.factors i,
      testNorm k 1 (f t - g t) ≤ exp (-(2*ε)*j) * K ^ length t) :
    |coeff k (P.finish C f) - coeff k (P.finish C g)| ≤ exp (H*Λ - ε*j) := by
  obtain ⟨n,V,hb,hv⟩ := h
  refine (Program.successive hb hK (gain_one hε _ _) (exp_pos _).le hf hg hd).trans ?_
  rw [mul_left_comm V,← mul_assoc,show H*Λ - ε*j = ε*j + -(2*ε)*j + H*Λ by ring,
    exp_add,exp_add]
  have hp := P.variation_nonneg.trans hb.signed
  exact mul_le_mul (mul_le_mul_of_nonneg_right (gain_power hε k j) (exp_pos _).le) hv
    (mul_nonneg hp (pow_nonneg (by linarith only [hK]) _)) (by positivity)

theorem Paid.recorded {u : Slot α β → ℝ} (h : P.Paid Λ (2*K) H) (hK : 1 ≤ K)
    (he : ∀ i, ∀ t ∈ P.factors i, |coeff 0 (f t)| ≤ K^length t ∧ |u t| ≤ K^length t ∧
      |coeff 0 (f t) - u t| ≤ exp (-ε*j) * K^length t) :
    |coeff 0 (P.finish C f) - P.finish (RingHom.id ℝ) u| ≤ exp (H*Λ - ε*j) := by
  obtain ⟨n,V,hb,hv⟩ := h
  refine (Program.recorded hb hK (exp_pos _).le he).trans ?_
  rw [mul_left_comm V,sub_eq_add_neg,← neg_mul,exp_add,mul_comm (exp (H*Λ))]
  exact mul_le_mul_of_nonneg_left hv (exp_pos _).le

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
