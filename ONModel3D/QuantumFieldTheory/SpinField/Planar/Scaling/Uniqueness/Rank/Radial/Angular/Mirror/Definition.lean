module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition

/-! The intermediate sphere exchanges the two radial boundaries of a
slice. Reflect the locations and reverse each of their charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Slice

variable (P : Slice s)

theorem lower_image (i : Fin P.n) :
    2*s ≤ radius (s • inversion (P.z i)) := by
  rw [radius_smul P.pos.le,inv_radius (P.good.2.1 i),← div_eq_mul_inv,
    le_div_iff₀ (radius_pos (P.good.2.1 i))]
  exact (mul_le_mul_of_nonneg_left (P.upper i) (mul_nonneg zero_le_two P.pos.le)).trans_eq (by ring)

theorem upper_image (i : Fin P.n) :
    radius (s • inversion (P.z i)) ≤ 1/2 := by
  rw [radius_smul P.pos.le,inv_radius (P.good.2.1 i),← div_eq_mul_inv,
    div_le_iff₀ (radius_pos (P.good.2.1 i))]
  exact (show s = 1/2*(2*s) by ring).trans_le
    (mul_le_mul_of_nonneg_left (P.lower i) (by norm_num))

def mirror : Slice s where
  n := P.n
  q i := !(P.q i)
  z i := s • inversion (P.z i)
  good := ⟨fun _ _ h => P.good.1 (inv_injective (smul_right_injective _ P.pos.ne' h)),
    fun i => smul_ne_zero P.pos.ne' (inv_ne (P.good.2.1 i)),
    fun i => (P.upper_image i).trans_lt (by norm_num)⟩
  pos := P.pos
  small := P.small
  lower := P.lower_image
  upper := P.upper_image

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
