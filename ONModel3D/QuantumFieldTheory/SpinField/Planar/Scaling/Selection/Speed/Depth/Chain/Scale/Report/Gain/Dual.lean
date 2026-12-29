module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized finite-column test attains the mixture contrast moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference
open Meet (Pair contrast)
open Meet.Clipping (direct)
open Meet.Reading (record)
open Selection.Return.Local (dual_mul dual_pow)

def mixtureMoment (P : Pair) (r : ℝ) (f : P.Ω → ℝ) : ℝ :=
  ∑ x ∈ P.atoms, (P.p x + P.q x) / 2 * |f x| ^ r

theorem exists_dual (P : Pair) {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : P.Ω → ℝ, mixtureMoment P (Real.conjExponent (k : ℝ)) f ≤ 1 ∧
      direct P f = 2 * (P.moment k) ^ ((k : ℝ)⁻¹) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let r := Real.conjExponent (k : ℝ)
  have hkr : (k : ℝ).HolderConjugate r := Real.HolderConjugate.conjExponent (by linarith)
  let M := P.moment k
  have hM : 0 ≤ M := sum_nonneg fun x hx =>
    mul_nonneg (div_nonneg (add_nonneg (P.left x hx) (P.right x hx)) zero_le_two) (by positivity)
  rcases hM.eq_or_lt with hz | hz
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · change mixtureMoment P r (fun _ => 0) ≤ 1
      simp only [mixtureMoment, abs_zero, Real.zero_rpow hkr.symm.ne_zero,
        mul_zero, sum_const_zero, zero_le_one]
    · change direct P (fun _ => 0) = 2 * M ^ ((k : ℝ)⁻¹)
      simp [direct, ← hz, Real.zero_rpow hkr.inv_pos.ne']
  let c := M ^ r⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hcr : c ^ r = M := Real.rpow_inv_rpow hz.le hkr.symm.ne_zero
  let g (x : P.Ω) := contrast (P.p x) (P.q x)
  let u (x : P.Ω) := g x * ‖g x‖ ^ ((k : ℝ) - 2)
  have hu (x : P.Ω) : |u x| ^ r = |g x| ^ k := by
    simpa only [u, Real.norm_eq_abs, Real.rpow_natCast] using dual_pow hkr (g x)
  have hp (x : P.Ω) : g x * u x = |g x| ^ k := by
    simpa only [u, Real.norm_eq_abs, Real.rpow_natCast] using dual_mul hk' (g x)
  refine ⟨fun x => u x / c, ?_, ?_⟩
  · calc
      mixtureMoment P r (fun x => u x / c) = M / M := by
        unfold mixtureMoment M Pair.moment
        rw [sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [abs_div, abs_of_pos hc, Real.div_rpow (abs_nonneg _) hc.le, hu, hcr, mul_div_assoc]
        rfl
      _ ≤ 1 := (div_self hz.ne').le
  · have hf : direct P (fun x => u x / c) = (2 * M) / c := by
      unfold direct M Pair.moment
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun x hx => ?_
      have hdiff : P.p x - P.q x = (P.p x + P.q x) * g x := by
        by_cases h : P.p x + P.q x = 0
        · rw [h, zero_mul]
          linarith only [h, P.left x hx, P.right x hx]
        · exact (mul_div_cancel₀ _ h).symm
      rw [← mul_div_assoc, hdiff, mul_assoc, hp]
      ring
    rw [hf, mul_div_assoc]
    congr 1
    apply (div_eq_iff hc.ne').mpr
    change M = M ^ ((k : ℝ)⁻¹) * M ^ r⁻¹
    rw [← Real.rpow_add hz, hkr.inv_add_inv_eq_one, Real.rpow_one]

theorem distance_of_dual {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {k : ℕ} {D : ℝ} (hk : 2 ≤ k) (a : ℕ) (p q : Letters A)
    (h : ∀ n (f : (record p q (box n)).Ω → ℝ),
      mixtureMoment (record p q (box n)) (Real.conjExponent (k : ℝ)) f ≤ 1 →
      |direct (record p q (box n)) f| ≤ 2 * (1 + (n : ℝ)) ^ a * D) :
    distance k a p q ≤ D := by
  apply ciSup_le
  intro n
  obtain ⟨f, hf, hval⟩ := exists_dual (record p q (box n)) hk
  have hbound := h n f hf
  have hm := (record_bounds k p q (box n)).1
  rw [hval, abs_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hm _))] at hbound
  apply (div_le_iff₀ (by positivity : 0 < (1 + (n : ℝ)) ^ a)).mpr
  linarith only [hbound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
