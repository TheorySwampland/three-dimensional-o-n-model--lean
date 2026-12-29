module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Placement
import Mathlib.Tactic.Linarith

/-! An annular sheet acts on a smaller sheet. Integrating the
ordinary product of the lattice probes implements this bounded action. -/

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

section
omit [MeasurableSpace X] [MeasurableSpace Y]
namespace Track

variable (A : Track α X) (B : Track α Y)

theorem apart_shrink (hα : 0 < α) (hs : UnitRadius s) (ha : ∀ x, Place s (A.z x)) :
    A.Apart (B.rescale hα hs.1 hs.2) := by
  obtain ⟨S,hS,_,hA⟩ := A.range
  obtain ⟨T,hT,_,hB⟩ := (B.rescale hα hs.1 hs.2).range
  refine apart_of_sets _ _ (hS.inter_right (isClosed_le (continuous_const (y := 2*s))
    continuous_radius)) (hT.inter_right (isClosed_le continuous_radius (continuous_const (y := s))))
    (fun x i => ⟨hA x i,(ha x).lower i⟩) ?_ ?_
  · intro y j
    refine ⟨hB y j,?_⟩
    change radius (s • B.z y j) ≤ s
    rw [radius_smul hs.1.le]
    exact mul_le_of_le_one_right hs.1.le ((B.good y).2.2 j).le
  refine Set.disjoint_left.mpr fun z hz ht => ?_
  have hl : 2*s ≤ radius z := hz.2
  have hu : radius z ≤ s := ht.2
  linarith only [hl,hu,hs.1]

theorem placed (g : Profile K Δ) (hα : 0 < α) (hs : UnitRadius s)
    (ha : ∀ x, Place s (A.z x)) (n : A.n ≤ 4) (x : X) (y : Y) :
    A.blend (B.rescale hα hs.1 hs.2) (A.apart_shrink B hα hs ha) K Δ (x,y) =
      g.insert s A.q n (A.z x) ((B.sheet y).value K Δ) := by
  rw [g.insert_eq A.q n (ha x),(g.action ((ha x).slice A.q) n).acts]
  rfl

end Track
end

namespace Packet

variable (P : Packet α μ) (Q : Packet α ρ)

def shrink (hα : 0 < α) (hs : UnitRadius s) : Packet α μ :=
  ⟨P.left.rescale hα hs.1 hs.2,P.right.rescale hα hs.1 hs.2,
    P.weight,P.continuous,P.bounded,P.integrable⟩

theorem shrink_read (hα : 0 < α) (hs : UnitRadius s) (ξ : Probe) :
    (P.shrink hα hs).read ξ = P.read (Probe.shrink hs ξ) := rfl

theorem separates (hα : 0 < α) (hs : UnitRadius s)
    (ha : ∀ x, Place s (P.left.z x)) (hb : ∀ x, Place s (P.right.z x)) :
    P.Separated (Q.shrink hα hs) :=
  ⟨P.left.apart_shrink Q.left hα hs ha,P.right.apart_shrink Q.right hα hs hb⟩

def operation (p : Profile K Δ) (s : ℝ) (n : P.left.n ≤ 4) (m : P.right.n ≤ 4) (x : X) :=
  P.weight x • Double.both (p.insert s P.left.q n (P.left.z x))
    (p.insert s P.right.q m (P.right.z x))

theorem operation_eq (p : Profile K Δ) (hα : 0 < α) (hs : UnitRadius s)
    (ha : ∀ x, Place s (P.left.z x)) (hb : ∀ x, Place s (P.right.z x))
    (n : P.left.n ≤ 4) (m : P.right.n ≤ 4) (x : X) (y : Y) :
    P.productAt (Q.shrink hα hs) (P.separates Q hα hs ha hb) K Δ (x,y) =
      P.operation p s n m x (Q.atPoint K Δ y) := by
  simp only [productAt,operation,shrink,atPoint,smul_apply,
    map_smul,Double.both_simple,mul_smul]
  rw [P.left.placed Q.left p hα hs ha n,P.right.placed Q.right p hα hs hb m,smul_comm]

variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
    [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure ρ]

theorem placed (r : Mesh ν K Δ α) (p : Profile K Δ) (hs : UnitRadius s)
    (ha : ∀ x, Place s (P.left.z x)) (hb : ∀ x, Place s (P.right.z x))
    (n : P.left.n ≤ 4) (m : P.right.n ≤ 4) :
    Integrable (fun x => P.operation p s n m x (Q.value K Δ)) μ ∧
    ((∫ x, P.operation p s n m x (Q.value K Δ) ∂μ),
      fun ξ => Q.read (Probe.shrink hs ξ) * P.read ξ) ∈ Image K Δ α := by
  let h := P.separates Q r.lower hs ha hb
  obtain ⟨hi,hm⟩ := P.product (Q.shrink r.lower hs) h r p.geometry
  have he (x : X) : (∫ y, P.productAt (Q.shrink r.lower hs) h K Δ (x,y) ∂ρ) =
      P.operation p s n m x (Q.value K Δ) := by
    unfold value
    rw [← (P.operation p s n m x).integral_comp_comm (Q.integrable_atPoint r p.geometry)]
    exact integral_congr_ae (ae_of_all _ (P.operation_eq Q p r.lower hs ha hb n m x))
  refine ⟨hi.integral_prod_left.congr (.of_forall he),?_⟩
  rw [integral_prod _ hi] at hm
  simp_rw [he] at hm
  have eq : (fun ξ => Q.read (Probe.shrink hs ξ) * P.read ξ) =
      fun ξ => P.read ξ * (Q.shrink r.lower hs).read ξ := by
    funext ξ
    rw [shrink_read,mul_comm]
  rwa [eq]

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
