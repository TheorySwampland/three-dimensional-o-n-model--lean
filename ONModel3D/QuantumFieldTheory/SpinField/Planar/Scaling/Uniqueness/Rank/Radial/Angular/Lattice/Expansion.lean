module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion

/-! The constant, first and second radial coefficients sample one
and the same inserted lattice polynomial. -/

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

namespace Packet

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (Q : Packet α μ) (r : Mesh ν K Δ α) (p : Profile K Δ) (hs : UnitRadius s)
    (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ)

include r p in
theorem constant :
    (Double.both (flow (magneticExtension K) Δ s) (flow (magneticExtension K) Δ s)
      (Q.value K Δ),fun ξ => Q.read (Probe.shrink hs ξ)) ∈ Image K Δ α := by
  convert image_mem (Q.shrink r.lower hs) K Δ using 1
  apply Prod.ext
  · change Double.both (flow (magneticExtension K) Δ s) (flow (magneticExtension K) Δ s)
      (∫ x, Q.atPoint K Δ x ∂μ) = ∫ x, (Q.shrink r.lower hs).atPoint K Δ x ∂μ
    rw [← (Double.both (flow (magneticExtension K) Δ s)
      (flow (magneticExtension K) Δ s)).integral_comp_comm (Q.integrable_atPoint r p.geometry)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [atPoint,shrink,map_smul,Double.both_simple]
    rw [Q.left.flow_value p.geometry r.lower hs,Q.right.flow_value p.geometry r.lower hs]
  rfl

include r in
theorem first :
    ((∫ z in W.site, κ z • p.linear s z (Q.value K Δ)),
      fun ξ => Q.read (Probe.shrink hs ξ) *
        ((Zone.ofWindow W).one α (hκ.comp continuous_subtypeVal)).read ξ) ∈ Image K Δ α := by
  let Z := Zone.ofWindow W
  let P := Z.one α (hκ.comp continuous_subtypeVal)
  erw [← Z.first (fun z => κ z • p.linear s z (Q.value K Δ))]
  exact (P.placed Q r p hs (fun z => W.pair z.property)
    (fun z => W.pair z.property) (show 2 ≤ 4 by decide) (show 2 ≤ 4 by decide)).2

theorem second :
    ((∫ u in W.clear, (κ u.1 * κ u.2) • p.quadratic s u (Q.value K Δ)),
      fun ξ => Q.read (Probe.shrink hs ξ) * ((1/2:ℝ) •
        (((Zone.ofWindow W).twin r.lower r.upper (hκ.comp continuous_subtypeVal) true).read ξ +
        ((Zone.ofWindow W).twin r.lower r.upper (hκ.comp continuous_subtypeVal) false).read ξ))) ∈
          Image K Δ α := by
  let Z := Zone.ofWindow W
  let P := Z.twin r.lower r.upper (hκ.comp continuous_subtypeVal)
  let f (b : Bool) (x : ↥Z.clear) :=
    (P b).operation p s (show 4 ≤ 4 from le_rfl) (show 4 ≤ 4 from le_rfl) x (Q.value K Δ)
  erw [← Z.second (fun u => (κ u.1 * κ u.2) • p.quadratic s u (Q.value K Δ))]
  refine mixed_image f (fun ξ => Q.read (Probe.shrink hs ξ)) (fun b => (P b).read) ?_ ?_
  · intro b
    exact (P b).placed Q r p hs (fun z => W.quad z.property.1 z.property.2)
      (fun z => W.quad z.property.1 z.property.2) le_rfl le_rfl
  intro u
  simp only [Profile.quadratic,Profile.mixture,Double.mixed,smul_apply,add_apply,smul_add]
  rw [smul_comm (κ _ * κ _) (1/2:ℝ),smul_comm (κ _ * κ _) (1/2:ℝ)]
  rfl

theorem expansion (hu : Δ ≤ 3/4) (t : ℝ) :
    (p.insertion hu W hκ t (Q.value K Δ),
      fun ξ => Q.read (Probe.shrink hs ξ) *
        (Zone.ofWindow W).multiplier r.lower r.upper (hκ.comp continuous_subtypeVal) t ξ)
      ∈ Image K Δ α := by
  let Z := Zone.ofWindow W
  let hw : Continuous (fun x : ↥Z.site => κ x.val) := hκ.comp continuous_subtypeVal
  let U := Z.one α hw
  let V := Z.twin r.lower r.upper hw
  exact series_image (fun ξ => Q.read (Probe.shrink hs ξ)) U.read
    (fun ξ => (1/2:ℝ) • ((V true).read ξ + (V false).read ξ)) t
    (Q.constant r p hs) (Q.first r p hs W hκ) (Q.second r p hs W hκ)

end Packet

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
