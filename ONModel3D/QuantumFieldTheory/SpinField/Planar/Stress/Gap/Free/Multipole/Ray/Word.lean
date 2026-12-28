module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Range

/-! # Charge products and their dilation-neutral squares -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

/-- Finite strings of charges, with signs for the rotation adjoints. -/
inductive Word (R : Action E) : Module.End ℝ E → Prop
  | one : Word R 1
  | dil : Word R R.D
  | raise (i) : Word R (R.P i)
  | lower (i) : Word R (R.K i)
  | axis (i) : Word R (R.T i)
  | neg {X} : Word R X → Word R (-X)
  | mul {X Y} : Word R X → Word R Y → Word R (X*Y)

variable {X Y : Module.End ℝ E}

theorem Word.adjoint (hw : Word R X) (hr : R.Law) (hb : R.Radial (Jet.pairing E)) :
    ∃ Y, Word R Y ∧ ∀ x y, ⟪X x,y⟫_ℝ = ⟪x,Y y⟫_ℝ := by
  induction hw with
  | one => exact ⟨_,.one,fun _ _ => rfl⟩
  | dil => exact ⟨_,.dil,hb.symmetric hr⟩
  | raise i => exact ⟨_,.lower i,hb.adj i⟩
  | lower i => exact ⟨_,.raise i,hb.reverse i⟩
  | axis i =>
    refine ⟨_,.neg (.axis i),fun x y => ?_⟩
    rw [LinearMap.neg_apply,inner_neg_right]
    exact hb.skew hr i x y
  | neg _ ih =>
    obtain ⟨Y,hY,h⟩ := ih
    exact ⟨_,hY.neg,fun _ _ => by rw [LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_left,
      inner_neg_right,h]⟩
  | mul _ _ ih ik =>
    obtain ⟨Y,hY,h⟩ := ih
    obtain ⟨Z,hZ,k⟩ := ik
    exact ⟨_,hZ.mul hY,fun _ _ => by rw [mul_apply_eq_comp,mul_apply_eq_comp,h,k]⟩

theorem Word.weight (hw : Word R X) (hr : R.Law) :
    ∃ d : ℝ, ∀ x, R.D (X x) = X (R.D x) + d • X x := by
  induction hw with
  | one => exact ⟨0,fun _ => by rw [zero_smul,add_zero]; rfl⟩
  | dil => exact ⟨0,fun _ => by rw [zero_smul,add_zero]⟩
  | raise i => exact ⟨1,fun _ => by rw [one_smul,hr.dp]⟩
  | lower i => exact ⟨-1,fun _ => by rw [neg_one_smul,hr.dk,sub_eq_add_neg]⟩
  | axis i => exact ⟨0,fun _ => by rw [zero_smul,add_zero,hr.dt]⟩
  | neg _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d,fun _ => by simp only [LinearMap.neg_apply,map_neg,h,neg_add,smul_neg]⟩
  | mul _ _ ih ik =>
    obtain ⟨d,h⟩ := ih
    obtain ⟨e,k⟩ := ik
    refine ⟨d+e,fun _ => ?_⟩
    simp only [mul_apply_eq_comp,h,k,map_add,map_smul,add_smul]
    abel

theorem Word.neutral (hw : Word R X) (hr : R.Law) (hb : R.Radial (Jet.pairing E)) :
    ∃ Y, Word R Y ∧ (∀ x y, ⟪X x,X y⟫_ℝ = ⟪x,Y y⟫_ℝ) ∧
      ∀ x, R.D (Y x) = Y (R.D x) := by
  obtain ⟨Z,hZ,had⟩ := hw.adjoint hr hb
  obtain ⟨d,hd⟩ := hw.weight hr
  have h (x y) : ⟪X x,X y⟫_ℝ = ⟪x,(Z*X) y⟫_ℝ := had x (X y)
  have hs (x y) : ⟪R.D x,y⟫_ℝ = ⟪x,R.D y⟫_ℝ := hb.symmetric hr _ _
  refine ⟨_,hZ.mul hw,h,fun x => ?_⟩
  apply ext_inner_left ℝ
  intro y
  rw [← hs,← h,← h]
  have hh := hs (X y) (X x)
  rw [hd,hd,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at hh
  exact add_right_cancel hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end
