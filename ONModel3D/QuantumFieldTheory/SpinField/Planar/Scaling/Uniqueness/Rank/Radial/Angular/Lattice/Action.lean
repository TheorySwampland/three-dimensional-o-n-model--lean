module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Projection

/-! Radial flow and half-turns transport both copies by reindexing
the same lattice probe. The energy factor is the change in mass. -/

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

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open Thermal.Dose
namespace Lattice

variable {α M : ℝ} {ν : Thermal.Bond.State}

open Leg (half)

def Probe.shrink (hs : UnitRadius s) (ξ : Probe) : Probe :=
  ξ.pull (fun x => s • x) (fun _ hx => smul_ne_zero hs.1.ne' hx)
    (fun _ _ => (continuous_id.const_smul s : Continuous (fun x : Point 2 => s • x)).continuousAt)

def Probe.rotate (i : Fin 3) (ξ : Probe) : Probe :=
  ξ.pull (half i) (fun x hx he => by
    have hh := half_radius i x
    rw [he,show radius (0:Point 2) = 0 by simp [radius]] at hh
    exact (radius_pos hx).ne hh) (fun _ _ => (half_continuous i).continuousAt)

theorem Track.flow_value {X : Type} [TopologicalSpace X] (A : Track α X)
    (g : Geometry K Δ) (hα : 0 < α) (hs : UnitRadius s) (x : X) :
    ((A.rescale hα hs.1 hs.2).sheet x).value K Δ =
      flow (magneticExtension K) Δ s ((A.sheet x).value K Δ) := by
  have hm : ((A.rescale hα hs.1 hs.2).sheet x).mass Δ =
      energy Δ A.n s * (A.sheet x).mass Δ := by
    change (∏ i, mass Δ ((s • A.z x) i)) = _ * ∏ i, mass Δ (A.z x i)
    simp only [Pi.smul_apply,mass_scale Δ hs.1,Finset.prod_mul_distrib,Fin.prod_const,energy]
  rw [Sheet.value_eq,Sheet.value_eq,hm,energy_eq _ _ hs.1,map_smul,
    Neutral.Fourier.flow_cosine g hs (A.sheet x).good,← mul_smul,mul_comm]
  rfl

variable (r : Mesh ν K Δ α) (g : Geometry K Δ) {v : Copies K Δ}

include r g in
theorem Certified.heat (hs : UnitRadius s) (hv : Certified α v) :
    Certified α (Double.both (flow (magneticExtension K) Δ s)
      (flow (magneticExtension K) Δ s) v) := by
  refine Certified.transport r g _ (Probe.shrink hs) ?_ hv
  intro X τ A
  exact ⟨A.rescale r.lower hs.1 hs.2,rfl,A.flow_value g r.lower hs,fun _ _ => rfl⟩

include r g in
theorem Certified.turn (i : Fin 3) (hv : Certified α v) :
    Certified α (Double.both (Leg.flip K Δ i) (Leg.flip K Δ i) v) := by
  refine Certified.transport r g _ (Probe.rotate i) ?_ hv
  intro X τ A
  exact ⟨A.turn i,rfl,fun x => ((A.sheet x).flip_value g i).symm,fun _ _ => rfl⟩

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
