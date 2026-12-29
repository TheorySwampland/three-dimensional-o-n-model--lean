module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Boost
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases

/-! Exchanging the two spatial coordinates preserves the plane pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Equator.Magnetic (kernel)
open NonGaussian.Harmonic.Spectrum (place place_sq)

/-- Swap the spatial coordinate order used by the two plane charts. -/
def swap : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

@[simp] theorem swap_zero (x : Plane) : swap x 0 = x 1 := by
  change x ((Equiv.swap (0 : Fin 2) 1).symm 0) = x 1
  rw [Equiv.symm_swap,Equiv.swap_apply_left]

@[simp] theorem swap_one (x : Plane) : swap x 1 = x 0 := by
  change x ((Equiv.swap (0 : Fin 2) 1).symm 1) = x 0
  rw [Equiv.symm_swap,Equiv.swap_apply_right]

@[simp] theorem swap_swap (x : Plane) : swap (swap x) = x := by
  ext i
  fin_cases i
  · change swap (swap x) 0 = x 0
    rw [swap_zero,swap_one]
  · change swap (swap x) 1 = x 1
    rw [swap_one,swap_zero]

theorem planeComplex_swap (x : Plane) : planeComplex (swap x) = ⟨x 1,x 0⟩ := by
  apply Complex.ext <;> simp only [planeComplex,swap_zero,swap_one]

theorem swap_preserving : MeasurePreserving swap volume volume := swap.measurePreserving

private theorem radius_swap (s : ℝ) (x y : Plane) :
    radius (Reading.event.symm (0,swap x) - Reading.event.symm (s,swap y)) =
      radius (Reading.event.symm (0,x) - Reading.event.symm (s,y)) := by
  rw [← Reading.event.symm.map_sub,← Reading.event.symm.map_sub,
    Collision.radius_eq_length,Collision.radius_eq_length]
  have h₁ : 0 ≤ NonGaussian.Harmonic.Magnetic.length (place (0-s) (swap x - swap y)) := norm_nonneg _
  have h₂ : 0 ≤ NonGaussian.Harmonic.Magnetic.length (place (0-s) (x-y)) := norm_nonneg _
  apply (sq_eq_sq₀ h₁ h₂).mp
  rw [place_sq,place_sq,← map_sub swap,swap.norm_map]

theorem planePair_swap {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (f g : Plane → ℝ) (s : ℝ) :
    planePair Q (f ∘ swap) (g ∘ swap) s = planePair Q f g s := by
  let e := swap.toHomeomorph.toMeasurableEquiv.prodCongr swap.toHomeomorph.toMeasurableEquiv
  have hpres : MeasurePreserving e volume volume := swap_preserving.prod swap_preserving
  let F (z : Plane × Plane) := kernel Q 2 ![0,0]
    ![Reading.event.symm (0,z.1),Reading.event.symm (s,z.2)] * f z.1 * g z.2
  calc
    _ = ∫ z, F (e z) := by
      have hsep : ∀ᵐ z : Plane × Plane, z.1 ≠ z.2 := by
        have h := (measurePreserving_prod_sub_swap (volume : Measure Plane) volume).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Plane)))
        exact h.mono fun _ hz => sub_ne_zero.mp hz
      refine integral_congr_ae ?_
      filter_upwards [hsep] with z hz
      have h₁ : Reading.event.symm (0,z.1) ≠ Reading.event.symm (s,z.2) :=
        fun h => hz (congrArg Prod.snd (Reading.event.symm.injective h))
      have h₂ : Reading.event.symm (0,swap z.1) ≠ Reading.event.symm (s,swap z.2) :=
        fun h => hz (swap.injective (congrArg Prod.snd (Reading.event.symm.injective h)))
      change kernel Q 2 ![0,0] ![Reading.event.symm (0,z.1),Reading.event.symm (s,z.2)] *
        f (swap z.1) * g (swap z.2) =
          kernel Q 2 ![0,0] ![Reading.event.symm (0,swap z.1),Reading.event.symm (s,swap z.2)] *
            f (swap z.1) * g (swap z.2)
      rw [Rigid.radial hν hS hp hQ h₁,Rigid.radial hν hS hp hQ h₂,radius_swap]
    _ = _ := hpres.integral_comp e.measurableEmbedding F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
