module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Ward

/-! Vacuum centering and a time slice at distance proportional to
the shell radius give a vanishing far-field flux. The input is only
a bound of degree three on the tensor against the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Scalar.Even (variance centeredPair centeredPair_norm_sq)
open Stress.Geometry (radius_smul)
open Stress.Fixed.Gap.Visitor (unitShell)

variable {S : LatticeFamily} {η r : ℝ}

theorem Estimate.pair (h : Estimate B F D) (hD : 0 < D)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hl : Curl.TensorLaw F)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (ht : 0 < t) (Y : Config 2 2) (hY : Rotation.Positive 0 Y) (i j : Fin 3) :
    |F 2 (fun _ => 0) Y i j (axisPoint (-t))| ≤
      D * (t^3)⁻¹ * Real.sqrt |variance Q Y| := by
  obtain ⟨v,_,hv,he⟩ := (h t ht i j).exists (by positivity)
  have h₀ : ⟪v,B.vector Even.empty⟫_ℂ = 0 := by
    rw [he,reading,Even.empty,hl.centered hs,Complex.ofReal_zero]
  have hh : ⟪v,centeredPair B Y hY⟫_ℂ =
      (F 2 (fun _ => 0) Y i j (axisPoint (-t)) : ℂ) := by
    rw [centeredPair,inner_sub_right,inner_smul_right,h₀,mul_zero,sub_zero,he]
    rfl
  have hn : ‖centeredPair B Y hY‖ = Real.sqrt |variance Q Y| := by
    rw [variance,← centeredPair_norm_sq hS hQ B Y hY,abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hu := (norm_inner_le_norm (𝕜 := ℂ) v (centeredPair B Y hY)).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rwa [hh,Complex.norm_real,Real.norm_eq_abs,hn] at hu

theorem Estimate.far (h : Estimate B F D) (hD : 0 < D)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hl : Curl.TensorLaw F)
    (hs : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (hg : Strict (profile Q) η) (hr : 0 < r) (hp : PairLaw F r) :
    Small (blowUp (pairTensor F r) 0) atTop := by
  intro ε hε
  let A := 9 * D * 16^3
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [Even.deep hS hQ hg hr (ε/A) (div_pos hε hA),
    eventually_gt_atTop (16*r)] with R hsmall hR u hu i j
  have hR₀ : 0 < R := (mul_pos (by norm_num : (0:ℝ)<16) hr).trans hR
  let x := R • u
  have hx : R ≤ radius x := by
    rw [show x = R • u from rfl,radius_smul hR₀.le]
    exact le_mul_of_one_le_right hR₀.le hu.1
  have hx₀ : x ≠ 0 := by
    intro he
    have hp := hR₀.trans_le hx
    rw [he] at hp
    norm_num [radius] at hp
  have hx₁ : x ≠ axisPoint r := by
    intro he
    rw [he,radius_axis hr] at hx
    linarith only [hx,hr,hR]
  obtain ⟨O,hO,hY,hd,hs'⟩ := tilt_far x hr hR₀ hx hR
  let Y := fun k : Fin 2 => O.mulVec (![0,axisPoint r] k - x) + axisPoint (-(R/16))
  have hv := hsmall Y hY hd hs'
  have ht : 0 < R/16 := by positivity
  have hT := hp.recover_bound hx₀ hx₁ O hO (R/16)
    (show 0 ≤ D * ((R/16)^3)⁻¹ * Real.sqrt |variance Q Y| from by positivity)
    (h.pair hD hS hQ hl hs ht Y hY) i j
  rw [blowUp,zero_add,abs_mul,abs_of_pos (pow_pos hR₀ 3)]
  refine (mul_le_mul_of_nonneg_left hT (pow_pos hR₀ 3).le).trans ?_
  calc
    _ = A * Real.sqrt |variance Q Y| := by unfold A; field_simp
    _ ≤ ε := (le_div_iff₀' hA).mp hv.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
