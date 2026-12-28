module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Uniform bounds for the two endpoint locations follow from
the same arm estimate. The unit may be any fixed positive
multiple of a probe calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Equator.Rigid (normalizedKernel)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ t : ℝ}
    {m : ℕ} {y : Config 2 m} {hS : IsRawField S} {z : Spacing → Spacing}

private theorem mesh_norm (p : ℕ+) (u : Site) :
    ‖position (inverseWidth p) u‖ = (p.val : ℝ)⁻¹ * ‖u‖ := norm_sample_site _ _

variable (hc : Controlled z) (hν : IsFreeBoundaryState betaChi ν)
include hc hν

theorem represent (l : Fin m → Fin 2) (hy : Function.Injective y)
    {U : Set (Point 2)} (ho : IsOpen U) (hu : ∀ i, y i ∈ U)
    (T : ℕ+ → Set Site) (hT : ∀ p, position (inverseWidth p) ⁻¹' U ⊆ T p) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F, Represents ν (T p) F (raw z p l y) A := by
  obtain ⟨t,hp,hle,hgeo⟩ := Endpoint.exists_layout hy ho hu
  obtain ⟨L,hL,hl⟩ := hc t hp hle
  refine ⟨L ^ m,pow_pos hL _,?_⟩
  filter_upwards [hgeo,hl] with p hg hstep
  have hg' : Layout (centers p y) (steps t p) (T p) :=
    ⟨hg.pos,hg.separate,fun i => (hg.support i).trans (hT p)⟩
  exact hg'.representative hν l hstep

theorem inside (y : Word) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F,
      Represents ν (box (2*p.val) : Set Site) F (Endpoint.inner z p y) A := by
  refine represent hc hν y.label y.distinct (U := {u | ‖u‖ < 2})
    (isOpen_lt continuous_norm continuous_const) ?_ _ ?_
  · intro i
    exact ((Collision.norm_le_radius _).trans_lt (y.inside i)).trans one_lt_two
  intro p u hu
  change ‖position (inverseWidth p) u‖ < 2 at hu
  rw [mesh_norm,inv_mul_lt_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply mem_box_norm.mpr
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (p.val : ℝ)] using hu.le

theorem outside (x : Word) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F,
      Represents ν (box (96*p.val) : Set Site)ᶜ F (outer z p x) A := by
  refine represent hc hν x.label (Endpoint.outer_injective x) (U := {u | 96 < ‖u‖})
    (isOpen_lt continuous_const continuous_norm) ?_ _ ?_
  · intro i
    change 96 < ‖(256:ℝ) • x.outer i‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 256)]
    linarith only [(x.outside i).trans_le (Collision.Ring.radius_le_two_norm _)]
  intro p u hu hm
  change 96 < ‖position (inverseWidth p) u‖ at hu
  rw [mesh_norm,lt_inv_mul_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply hu.not_ge
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (p.val : ℝ)] using mem_box_norm.mp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
