module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Price

/-! A fixed integer exponent simultaneously bounds the coarse estimates for all measured rows and sets the required separation accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


variable {f g : ℕ → ℝ}

open Screen (fee price bill)
open Grows (const)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

structure Bill (B m j k p M h n : ℕ) (C R S : ℝ) : Prop where
  pay : ∃ d : ℕ, ∃ β > (0:ℝ), ∃ v > (0:ℝ),
    (2:ℝ)^(2*p+1)*base j ≤ 1 ∧
    β ≤ 1 ∧ base j^h = β^2 ∧
    (k+1:ℝ) ≤ growth d j ∧ 18 ≤ growth d j ∧ exp 1 ≤ growth d j ∧
    growth d j ^ (13*k+9)*β ≤ base j ^ (d+1+2*M) ∧
    exp (S*j) ≤ growth d j ∧
    (count (radius B m j):ℝ) ≤ growth d j ∧
    fee k (exp (C*(1+j:ℝ))) ≤ growth d j ∧
    v*((k+1:ℝ)*(0+base j^n)) +
      16*(exp (R*j)+price (radius B m j) k (exp (C*(1+j:ℝ))))/v^2 ≤ (base j^h)^2

theorem factor_rate (M p d k : ℕ) :
    ∃ h : ℕ, ∀ᶠ j in atTop, ∃ β > (0:ℝ), (2:ℝ)^(2*p+1)*base j ≤ 1 ∧ β ≤ 1 ∧
      base j^h = β^2 ∧ growth d j^(13*k+9)*β ≤ base j^(d+1+2*M) := by
  let e := d*(13*k+9)+(d+1+2*M)
  have ht : Tendsto base atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp tendsto_natCast_atTop_atTop
  have hu := ht.const_mul ((2:ℝ)^(2*p+1))
  rw [mul_zero] at hu
  refine ⟨e*2,?_⟩
  filter_upwards [hu.eventually_le_const zero_lt_one] with j hj
  refine ⟨base j^e,pow_pos (base_pos j) _,hj,
    pow_le_one₀ (base_pos j).le (base_small j),pow_mul ..,?_⟩
  rw [growth,inv_pow,← pow_mul,show e = d*(13*k+9)+(d+1+2*M) from rfl,pow_add (base j) (d*(13*k+9)),← mul_assoc,
    inv_mul_cancel₀ (pow_pos (base_pos _) _).ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
