module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin

/-! Two real wall predictions as a single continuous complex probe.
The scalar multiplier may be merely measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prediction (Probe)
open Stress.Fixed (IsBoundedObservable IsScalarProbe prediction predictionWall gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)
open scoped ComplexConjugate

variable {l m : ℕ} {Y : Probe} {x : Site} {i : Fin 2}

open Stress.Fixed (coordinate_bounded continuous_gibbsAverage)

def leg (Y : Probe) (x : Site) (i : Fin 2) : Probe := fun σ => Y σ * (σ x).val i

theorem leg_bounded (hY : IsScalarProbe Y) (x : Site) (i : Fin 2) :
    IsBoundedObservable (leg Y x i) := hY.bounded.mul (coordinate_bounded x i)

theorem leg_local (hs : DependsOn Y (box (l/2) : Set Site)) (hx : x ∈ box (l/2)) (i : Fin 2) :
    DependsOn (leg Y x i) (box (l/2) : Set Site) := by
  intro σ τ h
  simp only [leg, hs h, h x hx]

def joint (Y : Probe) (x : Site) (m : ℕ) (σ : SpinConfiguration 2) : ℂ :=
  ⟨gibbsAverage (box (m-1)) (leg Y x 0) σ, gibbsAverage (box (m-1)) (leg Y x 1) σ⟩

theorem continuous_joint (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site))
    (hx : x ∈ box (l/2)) (hl : 0 < l) (hm : l ≤ m) : Continuous (joint Y x m) := by
  have hc (i) := continuous_gibbsAverage (leg_bounded hY x i)
    ((leg_local hs hx i).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega : l/2 ≤ m-1))))
  unfold joint
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp (hc 0)).add
    ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)

theorem joint_wall (hY : IsScalarProbe Y) (hs : DependsOn Y (box (l/2) : Set Site))
    (hx : x ∈ box (l/2)) (hl : 0 < l) (hm : l ≤ m) :
    DependsOn (joint Y x m) (predictionWall m) := by
  have hd (i) := wall_dependsOn (hl.trans_le hm) (leg_bounded hY x i).1
    ((leg_local hs hx i).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega : l/2 ≤ m))))
  exact fun _ _ h => Complex.ext (hd 0 h) (hd 1 h)

theorem prediction_le_joint (hY : IsScalarProbe Y) (x : Site) (m : ℕ) (i : Fin 2)
    (hc : Continuous (joint Y x m)) :
    prediction (leg Y x i) m ≤ ∫ σ, ‖joint Y x m σ‖ ∂(freeCube m).toMeasure := by
  rw [prediction_wall (leg_bounded hY x i).1]
  refine integral_mono (((leg_bounded hY x i).gibbsAverage _).integrable _).abs
    (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  fin_cases i
  · exact Complex.abs_re_le_norm (joint Y x m σ)
  · exact Complex.abs_im_le_norm (joint Y x m σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
