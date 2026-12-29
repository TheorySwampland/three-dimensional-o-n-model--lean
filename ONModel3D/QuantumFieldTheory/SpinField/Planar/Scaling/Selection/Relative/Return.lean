module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Finish
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! The strict power gain for finite holes and its application to the
reflected plane. Both estimates use the original free boundary state. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical Filter MeasureTheory
open NonGaussian (betaChi)

namespace Return

open StatisticalMechanics
open QFTInfra.Foundation (Point)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery (Cut)
open Recovery.Block (Generates)
open Letter.Packet.Field.Plane.Vertex (finiteHoleBound stripBelow)

theorem finite_return {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily} (hS : IsRawField S)
    (z : Spacing → Spacing) {a : ℕ → Spacing} (ha : Vanishing a) {d : ℝ} (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ i : ℕ, ∀ x : Point 2, x 0 = 0 → ∀ {μ : FieldLaw 2} {c : ℕ → Cut},
        let b := d/(4*(1+(i:ℝ)))^2
        Generates (stripBelow b d⁻¹) μ c → ∀ j (r : Spacing), r.val ≤ b →
          finiteHoleBound ν S z a c j x r (C*((i:ℝ)+1)^6) b ε :=
  Rank.finiteHoleBound_of_fits hν (Rank.fit hν) hS z ha hd

end Return

namespace Letter.Packet.Field.Plane.Vertex

open Stress
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Reference Meet.Reading
open LocalTest (regular)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    (v : Model Q Δ m A) (h : Joint Q) {z : space Q Δ} {F : regular v.fixed}
    {ν : Collision.State} {S : LatticeFamily} {probe : RealTest}
    {w : Spacing → Spacing} {a : ℕ → Spacing}

theorem saving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : probe ≠ 0) (hQ : Q ∈ clusterLaws ν S probe) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S w (a n)) atTop (𝓝 (normalizedLaw Q)))
    (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hz : z ∈ fixedEigen v.system v.orthogonal 3) (hl : Lowest z)
    (hF : F ∈ v.U.Sym v.fixed) :
    Saving h v z F := by
  obtain ⟨ε,C,hε,hC,hole⟩ :=
    Return.finite_return hν hS w ha (sub_pos.mpr v.actual.narrow)
  refine saving_of_finite_return v h hν hS hp hQ ha hlim hn hz hl hF hC.le hε 6 ?_
  intro n u hu _
  let b := layerAperture (1/2-v.a) (sub_pos.mpr v.actual.narrow) n
  obtain ⟨c,hc⟩ := Recovery.Block.generates (stripBelow b.val (1/2-v.a)⁻¹) (normalizedLaw Q)
  exact ⟨c,hc,hole n u hu hc⟩

end Letter.Packet.Field.Plane.Vertex
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
