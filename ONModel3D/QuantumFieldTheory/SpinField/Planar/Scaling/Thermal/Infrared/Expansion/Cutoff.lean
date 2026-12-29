module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Clipping

/-! One dyadic slope suffices to compare the cost of clipping to
the radial tail. Its choice depends only on the strict separation
between the backward price and the four-arm exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Magnify (Ready Rate)
open Correlation (tick tick_unit tick_add)
open Stress.Fixed.Construction.Trim (clip clip_error)

variable {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
    {Δ p C M K : ℝ} {n j k : ℕ}

variable {d : ℕ} {J B : ℝ}

theorem slope (hp : 0 < p) (hgap : p < 4*Δ) :
    ∃ d : ℕ, 0 < d ∧ p + d*p < d*(4*Δ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (p / (4*Δ-p))
  have hh := (div_lt_iff₀ (sub_pos.mpr hgap)).mp hd
  exact ⟨d,Nat.cast_pos.mp ((div_pos hp (sub_pos.mpr hgap)).trans hd),by linarith only [hh]⟩

theorem price_add (p : ℝ) (j k : ℕ) :
    price p (j+k) = price p j * price p k := by
  rw [price,price,price,pow_add,Real.mul_rpow (by positivity) (by positivity)]

theorem price_mul (p : ℝ) (d k : ℕ) :
    price p (d*k) = price (d*p) k := by
  rw [price,price,Nat.mul_comm,pow_mul,← Real.rpow_natCast _ d,← Real.rpow_mul (by positivity)]

theorem price_product (p q : ℝ) (k : ℕ) :
    price p k * price q k = price (p+q) k := by
  rw [price,price,price,Real.rpow_add (by positivity)]

theorem height_split (M K p : ℝ) (j k d : ℕ) :
    height M K p (j+k+d*k) = height M K p j * price (p + d*p) k := by
  rw [height,height,add_assoc,price_add,price_add p k,price_mul,price_product]
  ring

theorem price_small (hp : p < 0) : Tendsto (price p) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ)<2))
  unfold price
  simpa only [Function.comp_def,neg_neg] using ht

theorem cutoff (hd : p + d*p < d*(4*Δ)) (hJ : p + d*p < J)
    (M K B : ℝ) (j : ℕ) :
    Tendsto (fun k => height M K p (j+k+d*k) *
      (price (-(4*Δ)) (d*k) + (tick k)^J * B)) atTop (𝓝 0) := by
  have h₁ : p + d*p + d*(-(4*Δ)) < 0 := by linarith only [hd]
  have h₂ : p + d*p + -J < 0 := by linarith only [hJ]
  have ht := ((price_small h₁).add ((price_small h₂).mul_const B)).const_mul (height M K p j)
  rw [zero_mul,add_zero,mul_zero] at ht
  refine ht.congr fun k => ?_
  have ht' : (tick k)^J = price (-J) k := by
    rw [tick,price,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  rw [ht',height_split,price_mul,mul_assoc,mul_add (price _ _),← mul_assoc (price _ _),
    price_product,price_product]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
