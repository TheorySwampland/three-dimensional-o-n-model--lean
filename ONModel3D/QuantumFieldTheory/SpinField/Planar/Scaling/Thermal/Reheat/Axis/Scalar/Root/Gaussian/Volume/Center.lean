module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent

/-! A centered estimate on the unprojected scalar readings gives the
wall bounds for the normalized tensor columns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ δ η c C : ℝ}

theorem centered_of_scalar (hU : 0 ≤ U) (hq : 0 ≤ q) (hd : 0 < δ) (hγ : 7*δ ≤ γ)
    (h : d.ScalarBounds S K U q γ) : d.Centered S K δ (96*U) := by
  filter_upwards [h,d.scaling_price hq hd] with j hj hprice
  intro Q hQ b a z hr
  filter_upwards [hj Q hQ b a z hr] with k hk i t n hn hn'
  let s := a k
  let X := d.raw (b k) s (j+1)
  let Y := d.raw (b k) s j
  let x : ℝ := (d.extent s j:ℝ) / n
  let A : ℝ := (span s (j+1))⁻¹ ^ 3 * d.trim (j+1)^q
  have hsize := d.extent_one s j
  have hN : 2 * d.extent s j ≤ n := hn
  have hn₁ : 1 ≤ n := by omega
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega : 0 < d.extent s j))
    (Nat.cast_pos.mpr hn₁)
  have hx' : x ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn₁)).mpr (Nat.cast_le.mpr (by omega))
  have h₁ := d.reach_at s (j+1)
  have h₀ := (d.reach_at s j).trans
    ((adjacent s j).radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  unfold extent at hN
  have hbox₁ : Grid.Net.reach (span s (j+1)) (d.trim (j+1)) ≤ n-1 := by omega
  have hbox₀ : Grid.Net.reach (span s j) (d.trim j) ≤ n-1 := by omega
  have hX (p : Part) : Continuous (X p) ∧ DependsOn (X p) (box (n-1) : Set Site) :=
    ⟨(d.raw_local _ _ _ p).1,(d.raw_local _ _ _ p).2.mono
      (Finset.coe_subset.mpr (Cut.box_subset hbox₁))⟩
  have hY (p : Part) : Continuous (Y p) ∧ DependsOn (Y p) (box (n-1) : Set Site) :=
    ⟨(d.raw_local _ _ _ p).1,(d.raw_local _ _ _ p).2.mono
      (Finset.coe_subset.mpr (Cut.box_subset hbox₀))⟩
  have hT := Volume.tensor_prediction (b k) hn₁ hX hY (B := U * A * x^(3+γ))
    (fun p => hk p n hn hn') i t
  have hscale : d.column (b k) s (j+1) i t - d.column (b k) s j i t =
      (s.val^3)⁻¹ • ((fun σ => Grid.tensor X σ i t) - (fun σ => Grid.tensor Y σ i t)) := by
    funext σ
    simp only [column,step_raw,X,Y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
  change Volume.prediction (b k) (d.column (b k) s (j+1) i t - d.column (b k) s j i t) n ≤
    heightBound δ j * (96*U * x^(3+7*δ))
  have hm : 0 ≤ (s.val^3)⁻¹ := inv_nonneg.mpr (pow_nonneg s.property.le _)
  rw [hscale,Volume.prediction_smul,abs_of_nonneg hm]
  calc
    _ ≤ (s.val^3)⁻¹ * (96 * (U * A * x^(3+γ))) := mul_le_mul_of_nonneg_left hT hm
    _ = ((s.val^3)⁻¹ * A) * (96*U * x^(3+γ)) := by ring
    _ ≤ heightBound δ j * (96*U * x^(3+γ)) :=
      mul_le_mul_of_nonneg_right (hprice s) (mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lift_price hγ hx hx') (by positivity))
      (Real.rpow_nonneg (fraction_pos j).le _)

theorem construct_of_scalar (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hK : K ⊆ family S)
    (F : ∀ Q, Q ∈ K → Entries) (hF : d.Observations S K F)
    (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ) (h : d.ScalarBounds S K U q γ) :
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = F ∧ f.Common ∧ f.Visible := by
  let δ := min (γ/7) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδγ : 7*δ ≤ γ := by
    have hh : δ ≤ γ/7 := min_le_left _ _
    linarith only [hh]
  obtain ⟨V,hV,hw⟩ := d.walls hd (by positivity) (d.centered_of_scalar hU hq hd hδγ h)
  exact d.construct_of_walls hS hg hη hc hC hK F hF hd hd' hV hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
