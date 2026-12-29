module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier

/-! Essentially bounded real readings of the time-zero field act on the ambient and plane L² spaces. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence

open Critical Filter MeasureTheory
open Recovery.Plane (space planeSpace project)
open Recovery.Plane.Sheet
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped ComplexInnerProductSpace InnerProductSpace

abbrev lawMeasure (μ : FieldLaw 2) : Measure (Field 2) := μ.toMeasure

/-- A real reading of a field record with an essential bound. -/
structure Reading (μ : FieldLaw 2) (m : MeasurableSpace (Field 2)) where
  value : Field 2 → ℝ
  measurable : AEStronglyMeasurable[m] value (lawMeasure μ)
  bounded : ∃ C : ℝ, ∀ᵐ ω ∂lawMeasure μ, |value ω| ≤ C

namespace Reading

/-- The constant one reading of any record. -/
def one (μ : FieldLaw 2) (m : MeasurableSpace (Field 2)) : Reading μ m :=
  ⟨fun _ => 1, aestronglyMeasurable_const, ⟨1, .of_forall fun _ => by simp⟩⟩

variable {μ : FieldLaw 2} (B : Reading μ zeroRecord)

private def scale : ℝ := max 1 (Classical.choose B.bounded)

private theorem scale_pos : 0 < (scale B) := zero_lt_one.trans_le (le_max_left _ _)

private def unitValue (ω : Field 2) : ℝ :=
  max (-1) (min 1 ((scale B)⁻¹ * B.measurable.mk B.value ω))

private theorem unitValue_measurable : Measurable[zeroRecord] (unitValue B) := by
  let _ : MeasurableSpace (Field 2) := zeroRecord
  exact measurable_const.max (measurable_const.min
    (B.measurable.measurable_mk.const_mul _))

private theorem unitValue_bound (ω : Field 2) : |(unitValue B) ω| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem unitValue_ae : (unitValue B) =ᵐ[μ.toMeasure] fun ω => (scale B)⁻¹ * B.value ω := by
  filter_upwards [B.measurable.ae_eq_mk,Classical.choose_spec B.bounded] with ω hω hb
  have h : |(scale B)⁻¹ * B.value ω| ≤ 1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr (scale_pos B))]
    exact (mul_le_mul_of_nonneg_left (hb.trans (le_max_right _ _))
      (inv_nonneg.mpr (scale_pos B).le)).trans_eq (inv_mul_cancel₀ (scale_pos B).ne')
  change max (-1) (min 1 ((scale B)⁻¹ * B.measurable.mk B.value ω)) = (scale B)⁻¹ * B.value ω
  rw [← hω,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

/-- Multiplication by a bounded reading on the ambient L² space. -/
def ambientMul : Lp ℂ 2 μ.toMeasure →L[ℂ] Lp ℂ 2 μ.toMeasure :=
  ((scale B) : ℂ) • mul μ.toMeasure (unitValue B)
    ((unitValue_measurable B).mono zeroRecord_le le_rfl) (unitValue_bound B)

/-- Multiplication by a bounded reading on the time-zero Hilbert space. -/
def multiplier : space μ →L[ℂ] space μ :=
  ((scale B) : ℂ) • Recovery.Plane.Sheet.multiplier μ (unitValue B) (unitValue_measurable B) (unitValue_bound B)

theorem multiplier_val (x : space μ) : (B.multiplier x).val = B.ambientMul x.val := by
  change ((scale B) : ℂ) • (Recovery.Plane.Sheet.multiplier μ _ _ _ x).val = _
  exact congrArg (((scale B) : ℂ) • ·) (Recovery.Plane.Sheet.multiplier_apply μ _ _ _ x)

theorem ambientMul_apply (X : Lp ℂ 2 μ.toMeasure) :
    ⇑(B.ambientMul X) =ᵐ[μ.toMeasure] fun ω => (B.value ω : ℂ) * X ω := by
  let Y := mul μ.toMeasure (unitValue B)
    ((unitValue_measurable B).mono zeroRecord_le le_rfl) (unitValue_bound B)
  filter_upwards [Lp.coeFn_smul ((scale B) : ℂ) (Y X),
    mul_ae μ.toMeasure (unitValue B) ((unitValue_measurable B).mono zeroRecord_le le_rfl)
      (unitValue_bound B) X,(unitValue_ae B)] with ω hw hY hu
  change (((scale B) : ℂ) • Y X) ω = _
  rw [hw,Pi.smul_apply,hY,hu,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel_left₀ (scale_pos B).ne']

theorem multiplier_apply (x : space μ) :
    ⇑(B.multiplier x).val =ᵐ[μ.toMeasure] fun ω => (B.value ω : ℂ) * x.val ω :=
  B.multiplier_val x ▸ B.ambientMul_apply x.val

@[simp]
theorem one_multiplier (x : space μ) : (one μ zeroRecord).multiplier x = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(one μ zeroRecord).multiplier_apply x] with ω hω
  simpa [one] using hω

private theorem ambientMul_inner (X Y : Lp ℂ 2 μ.toMeasure) :
    ⟪B.ambientMul X,Y⟫ = ⟪X,B.ambientMul Y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.ambientMul_apply X,B.ambientMul_apply Y] with ω hX hY
  rw [hX,hY]
  change ⟪(B.value ω : ℂ) • X ω,Y ω⟫_ℂ = ⟪X ω,(B.value ω : ℂ) • Y ω⟫_ℂ
  rw [inner_smul_left,inner_smul_right]
  simp

theorem multiplier_adjoint : B.multiplier.adjoint = B.multiplier := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪(B.multiplier x).val,y.val⟫ = ⟪x.val,(B.multiplier y).val⟫
  rw [B.multiplier_val,B.multiplier_val,(ambientMul_inner B)]

theorem project_ambientMul (X : Lp ℂ 2 μ.toMeasure) :
    project μ (B.ambientMul X) = B.multiplier (project μ X) := by
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u,project μ (B.ambientMul X)⟫ = ⟪u.val,B.ambientMul X⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
    _ = ⟪(B.multiplier u).val,X⟫ := by rw [B.multiplier_val,(ambientMul_inner B)]
    _ = ⟪B.multiplier u,project μ X⟫ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm
    _ = ⟪u,B.multiplier (project μ X)⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,B.multiplier_adjoint]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
end
