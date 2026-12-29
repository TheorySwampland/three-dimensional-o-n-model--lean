module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step.Markov

/-! The two diagonal moment variables act by translating the lattice
in the two directions with a common positive time component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Plane (Whole forward forward_pow)

def offset (i : Fin 2) (L m p q : ℕ) : Site :=
  Pi.single 0 ((4*m*L : ℕ) : ℤ) + ((2*p : ℕ) : ℤ) • step i 1 + ((2*q : ℕ) : ℤ) • step i (-1)

private theorem offset_eq (i : Fin 2) (L m p q : ℕ) :
    Pi.single 0 ((4*m*L + 2*p + 2*q : ℕ) : ℤ) +
      ((2*p) • (Pi.single i.succ 1 : Site) + (2*q) • (-(Pi.single i.succ 1 : Site))) =
        offset i L m p q := by
  funext j
  by_cases h₀ : j = 0 <;> by_cases h₁ : j = i.succ <;>
    simp [offset, step, Critical.diagonalStep, h₀, h₁, nsmul_eq_mul, zsmul_eq_mul]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

private theorem star_U (i : Fin 2) :
    star (U hν i) = spatial hν (-(Pi.single i.succ 1)) (by rw [Pi.neg_apply, transverse_plane, neg_zero]) :=
  spatial_adjoint hν _ (transverse_plane i 1)

theorem unitary_left (i : Fin 2) : star (U hν i) * U hν i = 1 := by
  rw [star_U, U, spatial_add]
  simp only [neg_add_cancel, spatial_zero]

theorem unitary_right (i : Fin 2) : U hν i * star (U hν i) = 1 := by
  rw [star_U, U, spatial_add]
  simp only [add_neg_cancel, spatial_zero]

theorem forward_commute (i : Fin 2) : Commute (forward hν) (U hν i) :=
  (spatial_forward hν _ (transverse_plane i 1)).symm

theorem moments_offset (i : Fin 2) (L m : ℕ) (x : Whole ν) (p q : ℕ) :
    moments (forward hν) (U hν i) L m x p q =
      (inner ℂ x.val (bulkTranslate hν (offset i L m p q) x.val)).re := by
  let A := forward hν
  let W := U hν i
  have hAW : Commute A W := forward_commute hν i
  have hAS : Commute A (star W) := by
    rw [show star W = _ from star_U hν i]
    exact (spatial_forward hν _ (by rw [Pi.neg_apply, transverse_plane, neg_zero])).symm
  have hplus : (A^2*W^2)^p = A^(2*p)*W^(2*p) := by
    rw [(hAW.pow_pow 2 2).mul_pow, pow_mul A, pow_mul W]
  have hminus : (A^2*(star W)^2)^q = A^(2*q)*(star W)^(2*q) := by
    rw [(hAS.pow_pow 2 2).mul_pow, pow_mul A, pow_mul (star W)]
  have hfactor : A^(4*m*L)*((A^2*W^2)^p*(A^2*(star W)^2)^q) =
      A^(4*m*L + 2*p + 2*q)*(W^(2*p)*(star W)^(2*q)) := by
    rw [hplus, hminus, (hAW.symm.pow_pow (2*p) (2*q)).mul_mul_mul_comm,
      ← pow_add, ← mul_assoc, ← pow_add, Nat.add_assoc]
  have hspace : ((W^(2*p)*(star W)^(2*q)) x).val =
      bulkTranslate hν ((2*p) • (Pi.single i.succ 1 : Site) + (2*q) • (-(Pi.single i.succ 1 : Site))) x.val := by
    change (((U hν i)^(2*p)*(star (U hν i))^(2*q) : Whole ν →L[ℂ] Whole ν) x).val = _
    rw [star_U, U, spatial_pow, spatial_pow, spatial_add, spatial_val]
  change (inner ℂ x ((A^(4*m*L)*((A^2*W^2)^p*(A^2*(star W)^2)^q)) x)).re = _
  rw [hfactor]
  change (inner ℂ x ((forward hν ^ (4*m*L + 2*p + 2*q)) ((W^(2*p)*(star W)^(2*q)) x))).re = _
  rw [forward_pow, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← bulkTranslate_time, hspace, bulkTranslate_add, offset_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
