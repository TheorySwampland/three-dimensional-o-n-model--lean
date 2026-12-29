module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Entry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Multiplying two disjoint pairs produces four terms, one for each
choice of conjugations in the two independent angle copies. -/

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

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ρ : Measure Y}

namespace Packet

variable (P : Packet α μ) (Q : Packet α ρ)

structure Separated : Prop where
  left : P.left.Apart Q.left
  right : P.right.Apart Q.right

def stack (h : P.Separated Q) (a b : Bool) : Packet α (μ.prod ρ) where
  left := P.left.join Q.left h.left a
  right := P.right.join Q.right h.right b
  weight z := P.weight z.1 * Q.weight z.2
  continuous := (P.continuous.comp continuous_fst).mul (Q.continuous.comp continuous_snd)
  bounded := by
    obtain ⟨A,hA⟩ := P.bounded
    obtain ⟨B,hB⟩ := Q.bounded
    refine ⟨A*B,fun z => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hA z.1) (hB z.2) (abs_nonneg _) ((abs_nonneg _).trans (hA z.1))
  integrable := by
    refine (P.integrable.mul_prod Q.integrable).congr (ae_of_all _ ?_)
    rintro ⟨x,y⟩
    simp only [Track.join_fee]
    exact mul_mul_mul_comm _ _ _ _

end Packet

namespace Track

variable (A : Track α X) (B : Track α Y) (h : A.Apart B)

def blend (K : Kernel 2) (Δ : ℝ) (z : X × Y) :=
  (1/2:ℝ) • (((A.join B h false).sheet z).value K Δ +
    ((A.join B h true).sheet z).value K Δ)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem read_mul (ξ : Probe) (z : X × Y) :
    A.read ξ z.1 * B.read ξ z.2 =
      (1/2:ℝ) • ((A.join B h false).read ξ z + (A.join B h true).read ξ z) := by
  exact ξ.times A.q B.q (A.z z.1) (B.z z.2)

end Track

namespace Packet

variable (P : Packet α μ) (Q : Packet α ρ) (h : P.Separated Q)

def productAt (K : Kernel 2) (Δ : ℝ) (z : X × Y) :=
  (P.weight z.1 * Q.weight z.2) • Double.simple
    (P.left.blend Q.left h.left K Δ z) (P.right.blend Q.right h.right K Δ z)

private theorem expand_simple {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : ℝ) (a b c d : H) :
    w • Double.simple ((1/2 : ℝ) • (a + b)) ((1/2 : ℝ) • (c + d)) =
      (1/4 : ℝ) • ((w • Double.simple a c + w • Double.simple a d) +
        (w • Double.simple b c + w • Double.simple b d)) := by
  simp only [Double.simple,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    TensorProduct.add_tmul,TensorProduct.tmul_add,
    UniformSpace.Completion.coe_smul,UniformSpace.Completion.coe_add]
  module

theorem productAt_eq (K : Kernel 2) (Δ : ℝ) (z : X × Y) :
    P.productAt Q h K Δ z = (1/4:ℝ) •
      (((P.stack Q h false false).atPoint K Δ z + (P.stack Q h false true).atPoint K Δ z) +
       ((P.stack Q h true false).atPoint K Δ z + (P.stack Q h true true).atPoint K Δ z)) := by
  simp only [productAt,Track.blend,atPoint,stack]
  exact expand_simple _ _ _ _ _

theorem sample_mul (ξ : Probe) (z : X × Y) :
    P.sample ξ z.1 * Q.sample ξ z.2 = (1/4:ℝ) •
      (((P.stack Q h false false).sample ξ z + (P.stack Q h false true).sample ξ z) +
       ((P.stack Q h true false).sample ξ z + (P.stack Q h true true).sample ξ z)) := by
  simp only [sample,stack,smul_mul_assoc,mul_smul_comm,tensor_mul,
    P.left.read_mul Q.left h.left ξ z,P.right.read_mul Q.right h.right ξ z]
  ext t
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,tensor_apply,smul_eq_mul]
  ring

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
