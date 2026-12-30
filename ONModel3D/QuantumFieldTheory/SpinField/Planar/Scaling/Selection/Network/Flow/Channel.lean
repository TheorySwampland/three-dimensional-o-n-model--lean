module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecificLimits.Normed

/-! A self-adjoint step read through finitely many templates. The remainder
of the elimination contracts, so that the coefficients of the update form
a geometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Ring InnerProductSpace Topology

variable {H K W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A self-adjoint step with an eigenspace of value one, read through
finitely many inner and outer templates. The remainder of the elimination
contracts the step. -/
structure Channel (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K)
    (e : W →L[ℝ] H) (q : ℝ) : Prop where
  adjoint : ∀ x y, ⟪t x,y⟫_ℝ = ⟪x,t y⟫_ℝ
  fixed : t.comp e = e
  exhaust : ∀ x, t x = x → ∃ w, x = e w
  injective : Function.Injective e
  dual : D.comp (g.comp f) = 1
  dual' : (g.comp f).comp D = 1
  contract : ‖t * (1 - f.comp (D.comp g))‖ ≤ q
  small : q < 1

namespace Channel

variable {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K} {e : W →L[ℝ] H} {q : ℝ}

/-- The part of a step which survives one elimination. -/
def rest (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K) : H →L[ℝ] H :=
  t * (1 - f.comp (D.comp g))

/-- The coefficient which reads a column after `n+1` steps. -/
def coefficient (t : H →L[ℝ] H) (f : K →L[ℝ] H) (g : H →L[ℝ] K) (D : K →L[ℝ] K) (n : ℕ) :
    K →L[ℝ] K := g.comp ((rest t f g D^n).comp (t.comp (f.comp D)))

variable (h : Channel t f g D e q)

include h

omit [CompleteSpace K] [CompleteSpace W] [CompleteSpace H] in
theorem nonneg : 0 ≤ q := (norm_nonneg _).trans h.contract

omit [CompleteSpace K] [CompleteSpace W] [CompleteSpace H] in
theorem power_bound (n : ℕ) : ‖rest t f g D^n‖ ≤ q^n * ‖(1 : H →L[ℝ] H)‖ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul h.contract ih (norm_nonneg _) h.nonneg)

omit [CompleteSpace K] [CompleteSpace W] [CompleteSpace H] in
theorem coefficient_bound (n : ℕ) : ‖coefficient t f g D n‖ ≤
    (‖g‖ * ‖(1 : H →L[ℝ] H)‖ * ‖t.comp (f.comp D)‖) * q^n := by
  have hq := h.nonneg
  calc
    _ ≤ ‖g‖ * ((q^n * ‖(1 : H →L[ℝ] H)‖) * ‖t.comp (f.comp D)‖) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (h.power_bound n) (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace K] [CompleteSpace W] in
theorem unit : IsUnit (1 - rest t f g D) :=
  isUnit_one_sub_of_norm_lt_one (h.contract.trans_lt h.small)

omit [CompleteSpace K] [CompleteSpace W] in
/-- All coefficients together. -/
theorem total : HasSum (coefficient t f g D)
    (g.comp (((1 - rest t f g D)⁻¹ʳ).comp (t.comp (f.comp D)))) := by
  have hs := hasSum_geom_series_inverse (rest t f g D) (h.contract.trans_lt h.small)
  let L : (H →L[ℝ] H) →L[ℝ] K →L[ℝ] K :=
    (ContinuousLinearMap.compL ℝ K H K g).comp
      ((ContinuousLinearMap.compL ℝ K H H).flip (t.comp (f.comp D)))
  exact L.hasSum hs

omit [CompleteSpace K] [CompleteSpace W] in
/-- The coefficients weighted with the number of steps. -/
theorem weighted : HasSum (fun n : ℕ => (n+1:ℝ) • coefficient t f g D n)
    (g.comp (((1 - rest t f g D)⁻¹ʳ * (1 - rest t f g D)⁻¹ʳ).comp (t.comp (f.comp D)))) := by
  let r := rest t f g D
  let G := (1 - r)⁻¹ʳ
  have hr : ‖r‖ < 1 := h.contract.trans_lt h.small
  have hq := h.nonneg
  have hs : Summable fun n : ℕ => (n+1:ℝ) • r^n := by
    refine .of_norm_bounded (g := fun n : ℕ => ((n+1:ℝ) * q^n) * ‖(1 : H →L[ℝ] H)‖) ?_ fun n => ?_
    · refine Summable.mul_right _ ?_
      have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_of_nonneg hq]; exact h.small : ‖q‖ < 1)
      have h₂ := summable_geometric_of_lt_one hq h.small
      refine (h₁.add h₂).congr fun n => ?_
      ring
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.power_bound n) (by positivity)
  have hG : HasSum (fun n : ℕ => r^n) G := hasSum_geom_series_inverse r hr
  have hGr : (1-r) * G = 1 := Ring.mul_inverse_cancel _ h.unit
  have hGl : G * (1-r) = 1 := Ring.inverse_mul_cancel _ h.unit
  have hS : HasSum (fun n : ℕ => (n+1:ℝ) • r^n) (G*G) := by
    obtain ⟨S,hS⟩ := hs
    have h₁ : HasSum (fun n : ℕ => (n+1:ℝ) • r^(n+1)) (r*S) := by
      refine (hS.mul_left r).congr_fun fun n => ?_
      rw [mul_smul_comm,pow_succ']
    have h₂ : HasSum (fun n : ℕ => (n:ℝ) • r^n) (r*S) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      rw [Finset.sum_range_one,Nat.cast_zero,zero_smul,sub_zero]
      refine h₁.congr_fun fun n => ?_
      push_cast
      rfl
    have h₃ : HasSum (fun n : ℕ => (n+1:ℝ) • r^n) (r*S + G) := by
      refine (h₂.add hG).congr_fun fun n => ?_
      rw [add_smul,one_smul]
    have h₄ : S = r*S + G := hS.unique h₃
    have h₅ : (1-r)*S = G := by rw [sub_mul,one_mul,sub_eq_iff_eq_add,add_comm]; exact h₄
    have h₆ : S = G*G := by
      calc
        S = (G*(1-r))*S := by rw [hGl,one_mul]
        _ = G*((1-r)*S) := mul_assoc _ _ _
        _ = G*G := by rw [h₅]
    exact h₆ ▸ hS
  let L : (H →L[ℝ] H) →L[ℝ] K →L[ℝ] K :=
    (ContinuousLinearMap.compL ℝ K H K g).comp
      ((ContinuousLinearMap.compL ℝ K H H).flip (t.comp (f.comp D)))
  refine (L.hasSum hS).congr_fun fun n => ?_
  exact (map_smul L (n+1:ℝ) (r^n)).symm

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
