module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed

/-! The double inversion carrying a plane mirror to the radial
inversion. The center is fixed four units from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}


namespace Plane

def tip : Point 2 := (1/8:ℝ) • axis 2
def offset (x : Point 2) := inversion x - tip
def send (x : Point 2) := (1/8:ℝ) • inversion (offset x)

theorem tip_radius : radius tip ≤ 1/8 := by
  rw [tip,radius_smul (by norm_num : (0:ℝ) ≤ 1/8)]
  simp [axis,radius,Pi.single_apply]

theorem image_twice (x : Point 2) : image 4 (image 4 x) = x := by
  funext i
  by_cases hi : i = 2 <;> simp [image,hi]

theorem image_sq (x : Point 2) : radius (image 4 x)^2 = radius x^2 - 16*x 2 + 64 := by
  rw [radius_sq,radius_sq,dotProduct,dotProduct,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [image]
  norm_num
  ring

theorem offset_sq {x : Point 2} (hx : x ≠ 0) :
    radius (offset x)^2 = radius (image 4 x)^2 / (64 * radius x ^ 2) := by
  have hp := (radius_pos hx).ne'
  have he (z : Point 2) : radius (z-tip)^2 = radius z^2 - (z 2)/4 + 1/64 := by
    rw [radius_sq,radius_sq,dotProduct,dotProduct,Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [Pi.sub_apply,tip,Pi.smul_apply,axis,Pi.single_apply,
      smul_eq_mul]
    norm_num
    ring
  rw [offset,he,inv_radius hx,image_sq]
  change _ - (radius x ^ 2)⁻¹ * x 2 / 4 + _ = _
  field_simp
  ring

variable {x : Point 2}

theorem offset_radius (hx : x ≠ 0) :
    radius (offset x) = radius (image 4 x) / (8 * radius x) := by
  have hn : 0 ≤ radius (image 4 x) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
    (div_nonneg hn (mul_nonneg (by norm_num) (radius_pos hx).le))).mp
  rw [offset_sq hx,div_pow,mul_pow]
  norm_num

theorem offset_ne (hx : x ≠ 0) (hy : image 4 x ≠ 0) : offset x ≠ 0 := by
  have h := offset_radius hx
  intro he
  rw [he] at h
  have hp := div_pos (radius_pos hy) (mul_pos (by norm_num : (0:ℝ) < 8) (radius_pos hx))
  rw [← h] at hp
  simp [radius] at hp

theorem image_ne (hx : radius x < 1) : image 4 x ≠ 0 := by
  have hm := image_radius (by norm_num : (2:ℝ) ≤ 4) hx
  intro he
  rw [he] at hm
  norm_num [radius] at hm

theorem send_image (hx : x ≠ 0) (hy : image 4 x ≠ 0) :
    send (image 4 x) = inversion (send x) := by
  have hp := (radius_pos hx).ne'
  have hq := (radius_pos hy).ne'
  rw [send,send,inv_scale (by norm_num : (0:ℝ) < 1/8),inv_twice,
    inversion,offset_sq hy,image_twice]
  funext i
  simp only [offset,inversion,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,tip,axis,Pi.single_apply]
  by_cases hi : i = 2
  · subst i
    rw [image_sq]
    have hq' := (pow_ne_zero 2 hq)
    rw [image_sq] at hq'
    norm_num [image]
    field_simp
    ring
  simp only [image,hi,ite_false]
  field_simp
  ring

theorem good (a : Word) : Good (send ∘ a.point) := by
  have hh := Compressed.good tip_radius (Set.right_mem_Icc.mpr zero_le_one) a
  rw [one_smul,show Compressed.width 1 = 1/8*4 by unfold Compressed.width; norm_num] at hh
  have ha := hh.shrink (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  rw [smul_smul,show 1/4 * ((1:ℝ)/8*4) = 1/8 by norm_num] at ha
  exact ha

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
