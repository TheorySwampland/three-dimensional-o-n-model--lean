module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore the prescribed values inside the physical conditional law.
The bound for a single graph uses its bounded representative only
at the base measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law splice)
open Real (exp)

namespace Letter

variable {I A Ω E : Type} [Fintype I] [Fintype A] [DecidableEq I]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {K : Ω → I → Law A} {q : Law (I → A)}
    {κ C a b B u : ℝ} {g : (I → A) → ℝ}

structure Base (ν : Measure Ω) (K : Ω → I → Law A) (q : Law (I → A)) (κ : ℝ) : Prop where
  positive : 0 < κ
  unit : κ ≤ 1
  lower : ∀ x i y, κ ≤ (K x i).mass y
  measurable : ∀ i y, Measurable fun x => (K x i).mass y
  table : ∀ f : (I → A) → ℝ, (∫ x, (Law.array (K x)).mean f ∂ν) = q.mean f

theorem Base.restore (h : Base ν K q κ) (hg : ∀ w, g w ∈ Set.Icc 0 1)
    (J : Finset I) (y : I → A) (S : Ω → E) (hC : 0 ≤ C) (hs : ∀ x, ‖S x‖ ≤ C) :
    ‖∫ x, (Law.array (K x)).mean (fun w => g (splice J y w)) • S x ∂ν‖ ≤
      C * (κ⁻¹)^J.card * q.mean g := by
  have hb : Bounded (fun x => (Law.array (K x)).mean g) := by
    refine ⟨?_,fun _ => Law.mean_nonneg _ (fun _ => (hg _).1),
      fun _ => Law.mean_le _ (fun _ => (hg _).2)⟩
    exact Finset.measurable_fun_sum univ
      (f := fun w x => (Law.array (K x)).mass w * g w) fun w _ =>
      (Finset.measurable_fun_prod univ (f := fun i x => (K x i).mass (w i))
        fun i _ => h.measurable i _).mul_const _
  rw [← h.table,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hb.integrable _).const_mul _)
    (.of_forall fun x => ?_)
  let f := fun w => g (splice J y w)
  have hn : 0 ≤ (Law.array (K x)).mean f :=
    Law.mean_nonneg _ (fun _ => (hg _).1)
  have hl := pin_cost (K x) J y h.positive (h.lower x) (fun w => (hg w).1)
  change ‖(Law.array (K x)).mean f • S x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hn,mul_comm,mul_assoc,inv_pow]
  exact mul_le_mul (hs x) ((le_inv_mul_iff₀ (pow_pos h.positive _)).mpr hl) hn hC

/-- The high-complexity part uses total variation, the low part the
bounded representative. The factor for the activated set is paid once. -/
theorem Base.atom (h : Base ν K q κ) (hg : ∀ w, g w ∈ Set.Icc 0 1)
    (J : Finset I) (y : I → A) {l : ℕ} (hj : J.card ≤ l)
    (S : Ω → E) {x : E} (hx : x =
      ∫ z, (Law.array (K z)).mean (fun w => g (splice J y w)) • S z ∂ν)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (ht : ‖x‖ ≤ B * exp (-(a*u))) (hs : ∀ z, ‖S z‖ ≤ B * exp (b*u))
    (M : ℝ) :
    ‖x‖ ≤ (exp (-(a*M)) + exp (b*M)*q.mean g) * ((κ⁻¹)^l * B) := by
  have hn : 0 ≤ q.mean g := q.mean_nonneg fun _ => (hg _).1
  have hi := one_le_inv₀ h.positive |>.mpr h.unit
  have hp : B ≤ (κ⁻¹)^l * B := le_mul_of_one_le_left hB (one_le_pow₀ hi)
  by_cases he : u ≤ M
  · rw [hx]
    refine (h.restore hg J y S (mul_nonneg hB (Real.exp_pos _).le) hs).trans ?_
    calc
      _ ≤ B * exp (b*M) * (κ⁻¹)^l * q.mean g :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hb.le)) hB)
          (pow_le_pow_right₀ hi hj) (pow_nonneg (zero_le_one.trans hi) _) (by positivity)) hn
      _ = exp (b*M)*q.mean g * ((κ⁻¹)^l * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le)
        (hB.trans hp)
  rw [mul_comm B] at ht
  exact ht.trans (mul_le_mul ((Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (not_le.mp he).le ha.le))).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hn))) hp hB (by positivity))

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
