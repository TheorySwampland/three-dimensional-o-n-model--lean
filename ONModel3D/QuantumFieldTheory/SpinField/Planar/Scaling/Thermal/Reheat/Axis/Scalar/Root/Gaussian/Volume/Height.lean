module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The expense of clipping is covered at every intermediate wall,
including the largest fixed physical radius. Thus the estimates can
be verified on the actual untruncated difference in a centered cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable (d : Design) {δ : ℝ}

theorem lower_fraction (a : Spacing) (j : ℕ) {n : ℕ} (hn : 0 < n)
    (hn' : n ≤ innerRadius a 1) : fraction j ≤ (d.extent a j:ℝ) / n := by
  have h₀ : n ≤ meshRadius a := by
    have ht : 1 / (8 * a.val) ≤ a.val⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le a.property (le_mul_of_one_le_left a.property.le
        (by norm_num))
    exact hn'.trans ((Nat.floor_mono ht).trans (le_max_right _ _))
  have hl : (n:ℝ) ≤ level a (j+1) := Nat.cast_le.mpr (h₀.trans (Nat.le_add_right _ _))
  have hh : 1 ≤ d.trim (j+1) := d.trim_one _
  have hs := span_pos a (j+1)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),extent,Nat.cast_mul,Nat.cast_ofNat,
    reportRadius,schedule_at]
  have h₁ : fraction j * n ≤ 2 * span a (j+1) := by
    rw [span,fraction_succ]
    exact (mul_le_mul_of_nonneg_left hl (fraction_pos j).le).trans_eq (by ring)
  have h₂ : 2 * span a (j+1) ≤ 6 * (204 * span a (j+1) * d.trim (j+1)) := by
    linarith only [hs,mul_le_mul_of_nonneg_left hh hs.le]
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)))

private theorem power (hd : 0 < δ) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ j,
      (fraction j ^ (-(3+δ/8))) ^ p / (heightBound δ j) ^ (p-1) ≤
        heightBound δ j * fraction j ^ (3+7*δ) := by
  obtain ⟨q,hq⟩ := exists_nat_ge (56 + 24/δ)
  have hl : 24 ≤ ((q:ℝ)-56)*δ :=
    (div_le_iff₀ hd).mp (by linarith only [hq])
  refine ⟨q+1,by omega,fun j => ?_⟩
  have hf := fraction_pos j
  rw [heightBound,show q+1-1 = q by omega,
    ← Real.rpow_mul_natCast hf.le,← Real.rpow_mul_natCast hf.le,← Real.rpow_sub hf,
    Nat.cast_add,Nat.cast_one,← Real.rpow_add hf]
  exact Real.rpow_le_rpow_of_exponent_ge hf (fraction_le _) (by nlinarith only [hl,hd])

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {U : ℝ}

def Centered (S : LatticeFamily) (K : Set (FieldLaw 2)) (δ U : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ i t, ∀ n : ℕ,
      2*d.extent (a k) j ≤ n → n ≤ innerRadius (a k) 1 →
      Volume.prediction (b k)
        (d.column (b k) (a k) (j+1) i t - d.column (b k) (a k) j i t) n ≤
        heightBound δ j * (U * ((d.extent (a k) j:ℝ)/n)^(3+7*δ))

theorem walls (hd : 0 < δ) (hU : 0 ≤ U) (hw : d.Centered S K δ U) :
    ∃ V : ℝ, 1 ≤ V ∧ d.Walls S K δ V := by
  obtain ⟨D,hD,h⟩ := Volume.clipped_wall Current.bounded_twist
  obtain ⟨p,hp,he⟩ := power hd
  refine ⟨D*(U+1),one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_left hU),?_⟩
  filter_upwards [hw,d.volume_moment (by omega : 1 ≤ 2*p) (by positivity : 0 < δ/8)]
    with j hj hm
  intro Q hQ b a z hx
  have hM : 0 < heightBound δ j := Real.rpow_pos_of_pos (fraction_pos _) _
  filter_upwards [hj Q hQ b a z hx,hm hx.fine] with k hk hq i t
  have hl := d.extent_one (a k) j
  intro N o x
  refine h (b := b k) (A := fraction j ^ (-(3+δ/8))) hl
    ((d.column_continuous _ _ _ _ _).sub (d.column_continuous _ _ _ _ _))
    (d.pair_support (b k) (a k) j i t) hp hM ?_
  intro n hn hn'
  exact ⟨hq _ _ _ n hn,hk _ _ n hn hn',(he j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (fraction_pos j).le (d.lower_fraction (a k) j (by omega) hn')
      (by positivity)) hM.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
