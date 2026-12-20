module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.BondTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The two-component surface law in multiplicative circle coordinates.
The original Euclidean inner product becomes the real part of a quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

def complexCoord : SpinSpace 2 ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

def point : Spin 2 ≃ₜ Circle where
  toFun x := ⟨complexCoord x.val,by
    change complexCoord x.val ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,complexCoord.norm_map,norm_eq_of_mem_sphere]⟩
  invFun z := ⟨complexCoord.symm z.val, by
    rw [Metric.mem_sphere,dist_zero_right,complexCoord.symm.norm_map,Circle.norm_coe]⟩
  left_inv x := Subtype.ext (complexCoord.symm_apply_apply _)
  right_inv z := Circle.ext (complexCoord.apply_symm_apply _)
  continuous_toFun := continuous_induced_rng.mpr
    (complexCoord.continuous.comp continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.mpr (complexCoord.symm.continuous.comp
    (show Continuous fun z : Circle => z.val from continuous_subtypeVal))

def re (z : Circle) : ℝ := (z : ℂ).re
def im (z : Circle) : ℝ := (z : ℂ).im

theorem continuous_re : Continuous re :=
  Complex.continuous_re.comp (show Continuous fun z : Circle => z.val from continuous_subtypeVal)
theorem continuous_im : Continuous im :=
  Complex.continuous_im.comp (show Continuous fun z : Circle => z.val from continuous_subtypeVal)

theorem inner_eq (x y : Spin 2) : ⟪x.val,y.val⟫_ℝ = re (point x / point y) := by
  rw [real_inner_comm,← complexCoord.inner_map_map,Complex.inner,div_eq_mul_inv,re,
    Circle.coe_mul,Circle.coe_inv_eq_conj]
  rfl

def phaseMul (z : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := (z : ℂ) * w
  invFun w := (↑(z⁻¹) : ℂ) * w
  left_inv w := by dsimp only; rw [← mul_assoc, ← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]
  right_inv w := by dsimp only; rw [← mul_assoc, ← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' a w := by simp [Complex.real_smul,mul_left_comm]
  norm_map' w := by
    change ‖(z : ℂ) * w‖ = _
    rw [norm_mul,Circle.norm_coe,one_mul]

def spinMul (z : Circle) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  (complexCoord.trans (phaseMul z)).trans complexCoord.symm

theorem point_rotate (z : Circle) (s : Spin 2) :
    point (rotateSpin (spinMul z) s) = z * point s := by
  apply Circle.ext
  exact complexCoord.apply_symm_apply (phaseMul z (complexCoord s.val))

def uniform : Measure Circle := (sphereLaw 2).map point

instance uniform_probability : IsProbabilityMeasure uniform :=
  ⟨by rw [uniform,Measure.map_apply point.measurable MeasurableSet.univ,Set.preimage_univ,
    measure_univ]⟩

theorem point_preserving : MeasurePreserving point (sphereLaw 2) uniform :=
  ⟨point.measurable,rfl⟩

instance uniform_invariant : uniform.IsMulLeftInvariant := by
  constructor
  intro z
  have he : (fun x => z * x) ∘ point = point ∘ (rotateSpin (spinMul z)) :=
    funext fun s => (point_rotate z s).symm
  have hm : Measurable (fun x : Circle => z * x) := measurable_const.mul measurable_id
  rw [uniform,Measure.map_map hm point.measurable,
    he,← Measure.map_map point.measurable (rotateSpin _).measurable,
    (rotateSpin_measurePreserving (spinMul z)).map_eq]

instance uniform_openPos : uniform.IsOpenPosMeasure := by
  constructor
  intro U hu hn
  rw [uniform,Measure.map_apply point.measurable hu.measurableSet]
  exact ((hu.preimage point.continuous).measure_pos (sphereLaw 2)
    (hn.preimage point.surjective)).ne'

instance uniform_haar : uniform.IsHaarMeasure where

variable {I : Type} [Fintype I]

abbrev product (I : Type) [Fintype I] : Measure (I → Circle) := Measure.pi fun _ => uniform

def points (I : Type) : (I → Spin 2) ≃ₜ (I → Circle) :=
  Homeomorph.piCongrRight fun _ => point

theorem points_preserving (I : Type) [Fintype I] :
    MeasurePreserving (points I) (Measure.pi fun _ : I => sphereLaw 2) (product I) :=
  measurePreserving_pi (fun _ : I => sphereLaw 2) (fun _ => uniform)
    (f := fun _ => point) fun _ => point_preserving

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
