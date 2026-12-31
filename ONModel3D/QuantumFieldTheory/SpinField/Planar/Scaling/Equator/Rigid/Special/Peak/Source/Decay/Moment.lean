module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second moment against the finite law bounds the first
moment without a loss in the exponential series. In particular
there is no volume factor from the outermost lattice cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

variable {β B L : ℝ} {n : ℕ} {F : Config 2 n → ℝ}

def price (β : ℝ) := (edgeCost β + edgeCost β).toReal

def second (β B : ℝ) (n : ℕ) := B^2 * ((n:ℝ)^n * price β ^ n)

def majorant (B L β : ℝ) (n : ℕ) :=
  B * L^n * ways n * ((law.real univ) ^ n + price β ^ n) / n.factorial

theorem summable (B L β : ℝ) : Summable (majorant B L β) := by
  refine (Summable.mul_left B ((ways_series (L * law.real univ)).add
    (ways_series (L * price β)))).congr fun n => ?_
  simp only [majorant,mul_pow]
  ring

theorem moment (hb : β ∈ Ioo (1/2:ℝ) (3/4)) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable F (points n))
    (h : ∀ x : Config 2 n, Function.Injective x →
      |F x| ≤ B * ∏ i, near x i ^ (-β)) :
    Second (points n) (second β B n) F := by
  have hp : 0 ≤ β := by linarith only [hb.1]
  let P := graph hp
  have hd : ∀ᵐ x ∂points n, ENNReal.ofReal ((F x)^2) ≤ ENNReal.ofReal B ^ 2 * P.total x := by
    filter_upwards [(points_ac n).ae_le
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config n)] with x hx
    have hf (i) := (rpow_pos_of_pos (near_pos hx i) (-β)).le
    rw [← sq_abs]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2)).trans ?_
    rw [ENNReal.ofReal_pow (mul_nonneg hB (Finset.prod_nonneg fun i _ => hf i)),
      ENNReal.ofReal_mul hB,mul_pow,ENNReal.ofReal_prod_of_nonneg (fun i _ => hf i),
      ← Finset.prod_pow]
    exact mul_le_mul_right (Finset.prod_le_prod fun i _ => ticket hp x i) _
  have hs := lintegral_mono_ae hd
  rw [lintegral_const_mul _ (P.total_measurable n)] at hs
  have hu := hs.trans (mul_le_mul_right (P.total_bound n) _)
  have ht := finite hb.2
  have he := ENNReal.add_ne_top.mpr ⟨ht,ht⟩
  have hf : ENNReal.ofReal B ^ 2 * ((n : ℝ≥0∞)^n * (edgeCost β + edgeCost β)^n) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.pow_ne_top he))
  have h₀ : 0 ≤ᵐ[points n] fun x => (F x)^2 := .of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun x => (F x)^2) (points n) :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) h₀).mp
      (ne_of_lt (hu.trans_lt hf.lt_top))
  refine ⟨hi,((memLp_two_iff_integrable_sq hm).mpr hi).integrable (by norm_num),?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hu
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀),ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hB,ENNReal.toReal_natCast,second,price] using
    ENNReal.toReal_mono hf hu

theorem coefficient_bound (hB : 0 < B * L^n)
    (h : Second (points n) (second β (B * L^n) n) F) :
    ‖(∫ x, F x ∂points n) / n.factorial‖ ≤ majorant B L β n := by
  have ht := ways_pos n
  have ha := small_set h.2.1 h.1 h.2.2 (mul_pos hB ht) univ
  have hu : (points n).real univ = law.real univ ^ n := by
    rw [Measure.real,points,Measure.pi_univ]
    simp [Measure.real]
  rw [setIntegral_univ,hu,second,← ways_square] at ha
  rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right (ha.trans_eq ?_) (Nat.cast_nonneg _)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
