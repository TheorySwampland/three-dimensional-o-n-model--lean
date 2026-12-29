module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Average
import Mathlib.Tactic.Ring

/-! Each of the two replicas has its own independent envelope.
The product is integrable even if the two words share their sites. -/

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

variable (P : Packet α μ) (Q : Packet α ρ) (r : Mesh ν K Δ α)

include r in
theorem fee_bound (g : Geometry K Δ) : ∃ M : ℝ, ∀ x,
    ‖P.atPoint K Δ x‖ ≤ M * (P.left.fee x * P.right.fee x) := by
  obtain ⟨A,hA⟩ := P.bounded
  obtain ⟨B,hB,hb⟩ := P.left.value_bound r g
  obtain ⟨C,hC,hc⟩ := P.right.value_bound r g
  refine ⟨A * (B*C),fun x => ?_⟩
  rw [atPoint,norm_smul,Real.norm_eq_abs,Double.simple_norm]
  refine (mul_le_mul (hA x) (mul_le_mul (hb x) (hc x) (norm_nonneg _)
    ((norm_nonneg _).trans (hb x))) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((abs_nonneg _).trans (hA x))).trans_eq ?_
  ring

include r in
theorem integrable_atPoint [SecondCountableTopology X] [BorelSpace X]
    (g : Geometry K Δ) : Integrable (P.atPoint K Δ) μ := by
  obtain ⟨C,hc⟩ := P.fee_bound r g
  exact (P.integrable.const_mul C).mono' (P.continuous_atPoint g).aestronglyMeasurable
    (ae_of_all _ hc)

def entry (i : ℕ) (x : X) (y : Y) :=
  average ν (P.sample (r.outside i) x * Q.sample (r.inside i) y)

theorem entry_eq (i : ℕ) (x : X) (y : Y) :
    P.entry Q r i x y = P.weight x * Q.weight y *
      (r.pair i (P.left.sheet x) (Q.left.sheet y) *
       r.pair i (P.right.sheet x) (Q.right.sheet y)) := by
  rw [entry,sample,sample,smul_mul_assoc,mul_smul_comm,← evaluation_apply,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,evaluation_apply,tensor_mul,mean_tensor]
  rfl

theorem entry_limit (g : Geometry K Δ) (x : X) (y : Y) :
    Tendsto (fun i => P.entry Q r i x y) atTop (𝓝 ⟪P.atPoint K Δ x,Q.atPoint K Δ y⟫_ℝ) := by
  simp_rw [entry_eq,atPoint,real_inner_smul_left,real_inner_smul_right,
    Double.simple_inner,mul_assoc]
  exact ((r.pair_limit g _ _).mul (r.pair_limit g _ _)).const_mul _ |>.const_mul _

theorem entry_bound : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x y, |P.entry Q r i x y| ≤
    C * ((P.left.fee x * P.right.fee x) * (Q.left.fee y * Q.right.fee y)) := by
  obtain ⟨A,hA⟩ := P.bounded
  obtain ⟨B,hB⟩ := Q.bounded
  obtain ⟨C,_,hc⟩ := P.left.pair_bound Q.left r
  obtain ⟨D,_,hd⟩ := P.right.pair_bound Q.right r
  refine ⟨A * B * (C*D),?_⟩
  filter_upwards [hc,hd] with i hi hj
  intro x y
  rw [entry_eq,abs_mul,abs_mul,abs_of_nonneg
    (mul_nonneg (r.pair_nonneg ..) (r.pair_nonneg ..))]
  have hw := mul_le_mul (hA x) (hB y) (abs_nonneg _) ((abs_nonneg _).trans (hA x))
  have hl := (r.pair_nonneg ..).trans (hi x y)
  have hr := mul_le_mul (hi x y) (hj x y) (r.pair_nonneg ..) hl
  refine (mul_le_mul hw hr (mul_nonneg (r.pair_nonneg ..) (r.pair_nonneg ..))
    ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hw)).trans_eq ?_
  ring


variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
    [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure ρ]

theorem limit (g : Geometry K Δ) :
    Tendsto (fun i => average ν (P.read (r.outside i) * Q.read (r.inside i))) atTop
      (𝓝 ⟪P.value K Δ,Q.value K Δ⟫_ℝ) := by
  obtain ⟨C,hc⟩ := P.entry_bound Q r
  simp_rw [read,value,average_product ν (P.integrable_sample _) (Q.integrable_sample _),
    inner_product (P.integrable_atPoint r g) (Q.integrable_atPoint r g)]
  refine bounded_limit (fun i => ?_) (fun z => P.entry_limit Q r g z.1 z.2)
    ((P.integrable.mul_prod Q.integrable).const_mul C) ?_
  · exact (evaluation ν).integrable_comp
      ((P.integrable_sample _).mul_prod (Q.integrable_sample _))
  exact hc.mono fun _ hi z => hi z.1 z.2

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
