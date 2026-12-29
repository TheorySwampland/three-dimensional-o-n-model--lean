module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid

/-! The exterior probe in interior sphere coordinates. The lattice
spacing, radial scale and amplitude are independent positive inputs. -/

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


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open NonGaussian.Bridge.Arm
open Thermal.Infrared.Replica.Matching (charge)
open Angular.Lattice (gap gap_one)
namespace Response

variable {I : Type} {α C : ℝ}

open Stress.Shear.Net.Quadrature (tile)

def observable (A : Lattice.Angle) : Thermal.Bond.Observable := A.comp (XY.points Site)

def probe (Δ : ℝ) (s a b : Spacing) : Lattice.Probe :=
  let ξ : Lattice.Probe := {
    site := fun z => tile a (s.val • z)
    measurable := (measurable_translationSite a).comp (continuous_id.const_smul s.val :
      Continuous (fun x : Point 2 => s.val • x)).measurable
    unit := fun z => b.val * mass Δ z
    nonneg := fun _ => mul_nonneg b.property.le (mass_nonneg ..)
    continuous := fun _ hz => continuousAt_const.mul
      (continuous_radius.continuousAt.rpow_const (Or.inl (radius_pos hz).ne')) }
  ξ.pull inversion (fun _ hx => inv_ne hx) (fun _ hx => inv_continuousAt hx)

def mark (Δ : ℝ) (s a b : Spacing) {n : ℕ} (q : Fin n → Bool) (z : Config 2 n) :=
  (probe Δ s a b).mode q z

theorem site (Δ : ℝ) (s a b : Spacing) (z : Point 2) :
    (probe Δ s a b).site z = tile a (s.val • inversion z) := rfl

theorem unit (Δ : ℝ) (s a b : Spacing) (z : Point 2) :
    (probe Δ s a b).unit z = b.val * mass Δ (inversion z) := rfl

theorem mean_mark (ν : Thermal.Bond.State) (Δ : ℝ) (s a b : Spacing)
    {n : ℕ} (q : Fin n → Bool) (z : Config 2 n) :
    Lattice.mean ν (mark Δ s a b q z) =
      (∏ i, mass Δ (inversion (z i))) *
      (b.val^n * corr ν (charge q ((probe Δ s a b).site ∘ z))) := by
  rw [mark,Lattice.Probe.mode,← Lattice.scalar_apply,map_smul,Lattice.scalar_apply,
    Lattice.mean_test,smul_eq_mul,Lattice.Probe.multiplier]
  simp only [unit,Finset.prod_mul_distrib,Fin.prod_const]
  rw [mul_comm (b.val ^ n),mul_assoc]

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
