module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed smoothing at dyadic lengths. The top layer and the
successive detail terms reconstruct a point evaluation, with an
integrated error of arbitrary fixed order at every finer length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics MeasureTheory

def operator (b s : ℕ) : (Site → ℝ) →ₗ[ℝ] ℝ where
  toFun := K b s
  map_add' f g := by simp only [K,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by simp only [K,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,mul_sum,
    RingHom.id_apply]

variable {b s t : ℕ}

theorem telescope (hb : 1 ≤ b) (n : ℕ) (f : Site → ℝ) :
    f 0 = K b (2^n) f +
      ∑ i ∈ range n, (K b (2^i) f - K b (2^(i+1)) f) := by
  induction n with
  | zero => simp only [pow_zero,unit hb,sum_range_zero,add_zero]
  | succ n ih =>
    rw [sum_range_succ]
    exact ih.trans (by ring)

theorem between {X : Type*} [MeasurableSpace X] {A : ℝ}
    (b : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) (μ : Measure X)
    (F : Site → X → ℝ) (hF : ∀ z, Integrable (F z) μ) (hA : 0 ≤ A)
    (h : ∀ L, L.length = b → ∀ z ∈ box (b*t),
      (∫ a, |mixed L (fun x => F x a) z| ∂μ) ≤ A) :
    (∫ a, |K b s (fun x => F x a) - K b t (fun x => F x a)| ∂μ) ≤
      2 * mass b * (t:ℝ)^b * A := by
  have ha := error_integrable b (hs.trans ht) μ F hF hA h
  have hsub : box (b*s) ⊆ box (b*t) :=
    monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ (Nat.mul_le_mul_left _ ht)
  have hb := error_integrable b hs μ F hF hA
    (fun L hl z hz => h L hl z (hsub hz))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr ht) b)
    (mass_pos b).le) hA
  let G (r : ℕ) (a : X) := K b r fun x => F x a
  have hG (r : ℕ) : Integrable (G r) μ := integrable_K b r hF
  have hi (r : ℕ) : Integrable (fun a => |G r a - F 0 a|) μ :=
    ((hG r).sub (hF 0)).abs

  refine le_trans ?_ ((add_le_add (hb.trans hu) ha).trans_eq (by ring))
  change (∫ a, |G s a - G t a| ∂μ) ≤
    (∫ a, |G s a - F 0 a| ∂μ) + (∫ a, |G t a - F 0 a| ∂μ)
  rw [← integral_add (hi s) (hi t)]
  refine integral_mono ((hG s).sub (hG t)).abs ((hi s).add (hi t)) fun a => ?_
  exact (abs_sub_le (G s a) (F 0 a) (G t a)).trans_eq
    (congrArg (_ + ·) (abs_sub_comm (F 0 a) (G t a)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
