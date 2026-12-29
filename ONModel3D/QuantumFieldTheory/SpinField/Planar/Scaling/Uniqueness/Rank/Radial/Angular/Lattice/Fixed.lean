module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Product

/-! A fixed incoming word is a packet on a one-point probability space.
The formula retains the unscaled incoming coordinates. -/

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

def constantPacket (α : ℝ) (a b : Sheet) : Packet α (Measure.dirac ()) where
  left := Track.fixed α a Unit
  right := Track.fixed α b Unit
  weight _ := 1
  continuous := continuous_const
  bounded := ⟨1,fun _ => abs_one.le⟩
  integrable := by
    simp only [Track.fixed_fee,one_mul]
    exact integrable_const _

theorem constant_read (α : ℝ) (a b : Sheet) (ξ : Probe) :
    (constantPacket α a b).read ξ = tensor (ξ.read a) (ξ.read b) := by
  rw [Packet.read,integral_dirac]
  exact one_smul ℝ _

namespace Packet

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (P : Packet α μ) (r : Mesh ν K Δ α) (g : Geometry K Δ)
    (a b : Sheet)
    (ha : P.left.Apart (Track.fixed α a Unit))
    (hb : P.right.Apart (Track.fixed α b Unit))

def paired (K : Kernel 2) (Δ : ℝ) (x : X) := P.weight x • Double.simple
    (P.left.blend (Track.fixed α a Unit) ha K Δ (x,()))
    (P.right.blend (Track.fixed α b Unit) hb K Δ (x,()))

include r g in
theorem stamp :
    Integrable (P.paired a b ha hb K Δ) μ ∧
      ((∫ x, P.paired a b ha hb K Δ x ∂μ),
       fun ξ => tensor (ξ.read a) (ξ.read b) * P.read ξ) ∈ Image K Δ α := by
  let C := constantPacket α a b
  let h : P.Separated C := ⟨ha,hb⟩
  obtain ⟨hi,hm⟩ := P.product C h r g
  have he (x : X) : (∫ u, P.productAt C h K Δ (x,u) ∂Measure.dirac ()) =
      P.paired a b ha hb K Δ x := by
    rw [integral_dirac,productAt]
    change (P.weight x * 1) • _ = _
    rw [mul_one]
    rfl
  refine ⟨hi.integral_prod_left.congr (.of_forall he),?_⟩
  rw [integral_prod _ hi] at hm
  simp_rw [he] at hm
  have he' : (fun ξ => tensor (ξ.read a) (ξ.read b) * P.read ξ) =
      fun ξ => P.read ξ * C.read ξ := by
    funext ξ
    rw [mul_comm]
    unfold C
    rw [constant_read]
  rwa [he']

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
