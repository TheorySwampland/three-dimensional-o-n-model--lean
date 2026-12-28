module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Configuration

/-! The mixed Gram entry of two antipodal pairs is a single
four-point configuration with complex radial parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
variable {v w : Point 2} {U : Tensor}

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ) {z : ℂ} (hz : ‖z‖ = 1)
    (ht : 0 < t) (ht' : t < 1) (i j : Fin 2)

theorem directed :
    let a := doublet ht ht' i
    let b := (antipodal (point_unit hz) ht ht').word ![j,j]
    t • Fin.append a.outer b.point =
      (point ∘ frame (((t^2:ℝ):ℂ)*z)) ∘ order := by
  intro a b
  have hs : t • inversion (position t) = unitAxis := by
    rw [inversion,position_radius ht,position,smul_smul,smul_smul,
      show t * (t^2)⁻¹ * t = 1 by field_simp,one_smul]
    rfl
  have hn : t • inversion (-position t) = -unitAxis := by
    rw [inversion,radius_neg,smul_neg,smul_neg]
    exact congrArg Neg.neg hs
  funext k
  fin_cases k
  · exact hs.trans point_one.symm
  · exact hn.trans (by rw [← point_one,← point_neg]; rfl)
  · change t • (t • point z) = point (((t^2:ℝ):ℂ)*z)
    rw [point_mul,smul_smul,sq]
  · change t • (-(t • point z)) = point (-(((t^2:ℝ):ℂ)*z))
    rw [smul_neg,point_neg,point_mul,smul_smul,sq]

theorem interior (hz : ‖z‖ = 1) (ht : 0 < t) (ht' : t < 1) :
    Crossing.Mobius.Interior (((t^2:ℝ):ℂ)*z) := by
  have he : ‖((t^2:ℝ):ℂ)*z‖ = t^2 := by
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨norm_pos_iff.mp (he.symm ▸ sq_pos_of_pos ht),
    he.trans_lt (pow_lt_one₀ ht.le ht' (by decide))⟩

include h hz in
theorem angular_gram :
    ⟪vector (magneticExtension r.K) Δ (doublet ht ht' i),
      state (magneticExtension r.K) Δ ![j,j] ![t • point z,-(t • point z)]⟫_ℝ =
      r.K 4 ![j,j,i,i] (point ∘ frame (((t^2:ℝ):ℂ)*z)) := by
  let a := doublet ht ht' i
  have hg := antipodal (point_unit hz) ht ht'
  let b := hg.word ![j,j]
  let L : Fin 4 → Fin 2 := Fin.append a.label b.label
  let X : Config 2 4 := Fin.append a.outer b.point
  have hi : Function.Injective X := a.joint_distinct b
  have hh := (r.conformal 4 L X hi).1 1 0 t (by simp) ht
  simp only [Matrix.one_mulVec,add_zero,Nat.cast_ofNat,neg_mul,Real.rpow_neg ht.le] at hh
  have hp := Crossing.permute_four r.moments r.separated order ![j,j,i,i]
    _ (point_injective.comp (interior hz ht ht').frame_injective)
  have hb : state (magneticExtension r.K) Δ ![j,j] ![t • point z,-(t • point z)] =
      vector (magneticExtension r.K) Δ b := (vector_eq_state _ _ b).symm
  rw [hb,raw_inner h,weight]
  change (t^(4*Δ))⁻¹ * r.K 4 L X = _
  rw [← hh]
  change r.K 4 L (t • X) = _
  have hl : L = ![j,j,i,i] ∘ order := by funext k; fin_cases k <;> rfl
  have hx : t • X = (point ∘ frame (((t^2:ℝ):ℂ)*z)) ∘ order := directed hz ht ht' i j
  rw [hl,hx]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
