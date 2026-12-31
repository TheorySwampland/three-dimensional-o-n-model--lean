module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Root
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! A product of nearest-distance factors has a uniform second
moment. The centers may coincide and the radii may depend on the
entire configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

def volumeBox (R : ℝ) (n : ℕ) : Measure (Config 2 n) :=
  Measure.pi (fun _ => box R)

instance (R : ℝ) (n : ℕ) : IsFiniteMeasure (volumeBox R n) := by
  unfold volumeBox
  infer_instance

def rate (β R : ℝ) := (cost β R + cost β R).toReal

def charge {n : ℕ} (β : ℝ) (a b : Point 2) (x : Config 2 n) (i : Fin n) (f : ℝ) :=
  f ≤ weight β a (x i) ∨ f ≤ weight β b (x i) ∨ ∃ j, j ≠ i ∧ f ≤ weight β (x j) (x i)

def Bound {n : ℕ} (β R B : ℝ) (a b : Point 2) (F : Config 2 n → ℝ) : Prop :=
  ∀ᵐ x ∂volumeBox R n, ∃ f : Fin n → ℝ,
    (∀ i, 0 ≤ f i ∧ charge β a b x i (f i)) ∧ |F x| ≤ B * ∏ i, f i

variable {β R B : ℝ} {a b : Point 2} {n : ℕ} {F : Config 2 n → ℝ}

theorem Bound.square (h : Bound β R B a b F) (hb : 0 ≤ β) (hB : 0 ≤ B) :
    (∫⁻ x, ENNReal.ofReal ((F x)^2) ∂volumeBox R n) ≤
      (ENNReal.ofReal B)^2 * ((n : ℝ≥0∞)^n * (cost β R + cost β R)^n) := by
  let P := prices hb R a b
  have hd : ∀ᵐ x ∂volumeBox R n,
      ENNReal.ofReal ((F x)^2) ≤ ENNReal.ofReal B ^ 2 * P.total x := by
    filter_upwards [h] with x hx
    obtain ⟨f, hf, hx⟩ := hx
    rw [← sq_abs]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hx 2)).trans ?_
    rw [ENNReal.ofReal_pow (mul_nonneg hB (Finset.prod_nonneg fun i _ => (hf i).1)),
      ENNReal.ofReal_mul hB, mul_pow, ENNReal.ofReal_prod_of_nonneg (fun i _ => (hf i).1),
      ← Finset.prod_pow]
    exact mul_le_mul_right (Finset.prod_le_prod fun i _ => charges hb R a b x i (hf i).2) _
  refine (lintegral_mono_ae hd).trans ?_
  rw [lintegral_const_mul _ (P.total_measurable n)]
  exact mul_le_mul_right (P.total_bound n) _

theorem Bound.integral (h : Bound β R B a b F) (hb : 0 ≤ β) (hh : β < 3/4)
    (hB : 0 ≤ B) (hm : AEStronglyMeasurable F (volumeBox R n)) :
    Integrable (fun x => (F x)^2) (volumeBox R n) ∧ Integrable F (volumeBox R n) ∧
      (∫ x, (F x)^2 ∂volumeBox R n) ≤ B^2 * ((n : ℝ)^n * rate β R ^ n) := by
  have hc := cost_finite hh R
  have he := ENNReal.add_ne_top.mpr ⟨hc, hc⟩
  have hs := h.square hb hB
  have hf : ENNReal.ofReal B ^ 2 * ((n : ℝ≥0∞)^n * (cost β R + cost β R)^n) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top he))
  have hp : 0 ≤ᵐ[volumeBox R n] fun x => (F x)^2 := .of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun x => (F x)^2) (volumeBox R n) :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) hp).mp
    (ne_of_lt (hs.trans_lt hf.lt_top))
  refine ⟨hi, ((memLp_two_iff_integrable_sq hm).mpr hi).integrable (by norm_num), ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hs
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hp), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hB, ENNReal.toReal_natCast, rate] using
    ENNReal.toReal_mono hf hs


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
