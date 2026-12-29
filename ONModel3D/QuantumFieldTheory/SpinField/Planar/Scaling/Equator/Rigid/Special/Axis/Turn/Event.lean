module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Geometry
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The ordinary Lorentz boost and the wedge reflection on physical event coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic
open UniqueCFT.Geometry.Wedge Real

abbrev Event := ℝ × Plane

private theorem event_ext {p q : Event} (hu : p.1 = q.1) (hz : p.2 0 = q.2 0)
    (hx : p.2 1 = q.2 1) : p = q := by
  refine Prod.ext hu ?_
  ext i
  fin_cases i
  · exact hz
  · exact hx

private theorem boost_time (s : ℝ) (p : Event) :
    (Spectrum.boost 0 s p).1 = cosh s * p.1 + sinh s * p.2 0 := rfl

private theorem boost_longitudinal (s : ℝ) (p : Event) :
    (Spectrum.boost 0 s p).2 0 = cosh s * p.2 0 + sinh s * p.1 := by
  simp only [Spectrum.boost,PiLp.add_apply,PiLp.smul_apply,Spectrum.basis_self,smul_eq_mul,mul_one]
  ring

private theorem boost_transverse (s : ℝ) (p : Event) :
    (Spectrum.boost 0 s p).2 1 = p.2 1 := by
  simp [Spectrum.boost,Spectrum.basis,PiLp.add_apply,PiLp.smul_apply]

private theorem boost_cancel (s : ℝ) (p : Event) : Spectrum.boost 0 (-s) (Spectrum.boost 0 s p) = p := by
  apply event_ext
  · simp only [boost_time,boost_longitudinal,cosh_neg,sinh_neg]
    linear_combination p.1 * cosh_sq_sub_sinh_sq s
  · simp only [boost_time,boost_longitudinal,cosh_neg,sinh_neg]
    linear_combination p.2 0 * cosh_sq_sub_sinh_sq s
  · simp only [boost_transverse]

/-- The boost in the first spatial direction as a continuous linear equivalence. -/
def lorentz (s : ℝ) : Event ≃L[ℝ] Event :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Spectrum.boost 0 s
      invFun := Spectrum.boost 0 (-s)
      left_inv := boost_cancel s
      right_inv := fun p => by simpa only [neg_neg] using boost_cancel (-s) p
      map_add' := fun p q => by
        apply event_ext
        · simp [boost_time,PiLp.add_apply]
          ring
        · simp [boost_longitudinal,PiLp.add_apply]
          ring
        · simp [boost_transverse,PiLp.add_apply]
      map_smul' := fun c p => by
        apply event_ext
        · simp [boost_time,PiLp.smul_apply,smul_eq_mul]
          ring
        · simp [boost_longitudinal,PiLp.smul_apply,smul_eq_mul]
          ring
        · simp [boost_transverse,PiLp.smul_apply] }

theorem lorentz_apply (s : ℝ) (p : Event) : lorentz s p = Spectrum.boost 0 s p := by
  unfold lorentz
  rfl

theorem lorentz_time (s : ℝ) (p : Event) :
    (lorentz s p).1 = cosh s * p.1 + sinh s * p.2 0 := boost_time s p

theorem lorentz_longitudinal (s : ℝ) (p : Event) :
    (lorentz s p).2 0 = cosh s * p.2 0 + sinh s * p.1 := boost_longitudinal s p

theorem lorentz_transverse (s : ℝ) (p : Event) : (lorentz s p).2 1 = p.2 1 :=
  boost_transverse s p

theorem lorentz_symm_apply (s : ℝ) (p : Event) : (lorentz s).symm p = lorentz (-s) p := by
  unfold lorentz
  rfl

@[simp] theorem lorentz_neg_apply (s : ℝ) (p : Event) : lorentz (-s) (lorentz s p) = p :=
  boost_cancel s p

@[simp] theorem lorentz_apply_neg (s : ℝ) (p : Event) : lorentz s (lorentz (-s) p) = p := by
  simpa only [neg_neg] using lorentz_neg_apply (-s) p

private def flipFun (p : Event) : Event := (-p.1, WithLp.toLp 2 ![-p.2 0,p.2 1])

private theorem flipFun_cancel (p : Event) : flipFun (flipFun p) = p := by
  apply event_ext <;> simp [flipFun]

/-- Reflect time and the first spatial coordinate and keep the transverse coordinate. -/
def flip : Event ≃L[ℝ] Event :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flipFun
      invFun := flipFun
      left_inv := flipFun_cancel
      right_inv := flipFun_cancel
      map_add' := fun p q => by
        apply event_ext <;> simp [flipFun,PiLp.add_apply,add_comm]
      map_smul' := fun c p => by
        apply event_ext <;> simp [flipFun,PiLp.smul_apply] }

@[simp] theorem flip_time (p : Event) : (flip p).1 = -p.1 := by
  unfold flip flipFun
  rfl

@[simp] theorem flip_longitudinal (p : Event) : (flip p).2 0 = -p.2 0 := by
  unfold flip flipFun
  rfl

@[simp] theorem flip_transverse (p : Event) : (flip p).2 1 = p.2 1 := by
  unfold flip flipFun
  rfl

theorem flip_symm_apply (p : Event) : flip.symm p = flip p := by
  unfold flip
  rfl

@[simp] theorem flip_flip (p : Event) : flip (flip p) = p := flipFun_cancel p

theorem origin_lorentz (s : ℝ) (p : Event) (z : EnergyPoint) :
    origin (lorentz s p) z = origin p (Spectrum.boost 0 s z) := by
  simp only [origin,lorentz_time,lorentz_longitudinal,lorentz_transverse,
    boost_time,boost_longitudinal,boost_transverse]
  ring

private theorem abs_lt_null (u z : ℝ) : |u| < z ↔ 0 < z-u ∧ 0 < z+u := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem lorentz_wedge_iff (s : ℝ) (p : Event) :
    |(lorentz s p).1| < (lorentz s p).2 0 ↔ |p.1| < p.2 0 := by
  have hq : (lorentz s p).2 0 - (lorentz s p).1 = exp (-s) * (p.2 0-p.1) := by
    rw [lorentz_longitudinal,lorentz_time,cosh_eq,sinh_eq]
    ring
  have hv : (lorentz s p).2 0 + (lorentz s p).1 = exp s * (p.2 0+p.1) := by
    rw [lorentz_longitudinal,lorentz_time,cosh_eq,sinh_eq]
    ring
  rw [abs_lt_null,abs_lt_null,hq,hv,mul_pos_iff_of_pos_left (exp_pos _),
    mul_pos_iff_of_pos_left (exp_pos _)]

theorem flip_lorentz_opposite_iff (s : ℝ) (p : Event) :
    |(flip (lorentz s p)).1| < -(flip (lorentz s p)).2 0 ↔ |p.1| < p.2 0 := by
  simpa only [flip_time,flip_longitudinal,abs_neg,neg_neg] using lorentz_wedge_iff s p

theorem location_wedge_iff (p : Event) :
    Margin.location 0 p ∈ region 0 ↔ |p.1| < p.2 0 := by
  change Margin.location 0 p ∈ region (const 0) ↔ _
  rw [region_const,abs_lt]
  simp only [Margin.location,ofSpaceTime,zero_add,Set.mem_ofPred_eq]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem location_opposite_iff (p : Event) :
    Margin.location 0 p ∈ opposite 0 ↔ |p.1| < -p.2 0 := by
  rw [opposite,Set.mem_preimage,neg_zero]
  change reflect (Margin.location 0 p) ∈ region (const 0) ↔ _
  rw [region_const,abs_lt]
  simp only [reflect,Margin.location,ofSpaceTime,zero_add,Set.mem_ofPred_eq]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
