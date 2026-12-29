module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reduce.Eventual
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Scaling.Equator.Loop.Time
open Recovery.Plane.Embedding (lattice realVector physical magnetic)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {h h₂ : Lp ℝ 2 μ.toMeasure} (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hh₂ : h₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) (hsq : ⇑h₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2)

open Footprint (planeLift)
open Rectangle (hole collar coord)
open Finset StatisticalMechanics

variable {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im)
    (hB : h ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v))
      2 μ.toMeasure)
    {δ : ℝ} (hδ : 0 < δ)

local notation "R" => (fun i => (Subtype.val (a i))⁻¹)

include hre him hB hδ hb hsq

/-- Direct physical matrix-element form of recovery in the enlarged
box. The product is the finite joint resampling matrix at every scale. -/
theorem interior_of_matrix
    (he : ∀ᶠ M : ℝ in atTop, ∀ᶠ w : ℝ in 𝓝[>] 0,
      let T := Light.Ultra.operator V (Layer.joint (hole R u v δ M w) (collar R u v δ M w) univ)
      let j := physical r hν hS ha hl hn hu hv
      ⟪j (realVector h hh), T (j (realVector h hh))⟫ =
        ⟪j (realVector h₂ hh₂), T (Light.Ultra.vector V Light.Wave.state)⟫) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ
        ((Cell.information (Reduce.center (a i) u v δ)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  have ht := (Reduce.inverse_tendsto ha).mono_left hu
  have ho (d : Fin 2) : coord u d ≤ coord v d := by
    fin_cases d
    · exact hre
    · exact him
  refine Reduce.far r hν hS ha hl hn hre him hB hb hu ?_
  filter_upwards [he,Reduce.eventually_frame u v δ] with M heM hM
  obtain ⟨hm,hbot,htop,hframe⟩ := hM
  refine Reduce.seams r hν hS ha hl hn hre him hB hb hu hδ hm hbot htop ?_
  filter_upwards [heM,Reduce.eventually_width hδ] with w hew hw
  obtain ⟨hw₀,hwδ,hw₁⟩ := hw
  exact localization r hν hS ha hl hn hu hv hh hh₂ hb hsq
    (hole R u v δ M w) (collar R u v δ M w) (Seam.lattice a u v δ M w)
    (Seam.place_of_not_mem a hw₀.le hwδ hw₁) (div_pos hw₀ (by norm_num : (0:ℝ) < 3)) ht
    (Rectangle.eventually_separated ht ho hδ hw₀)
    (Rectangle.eventually_room ht ho hδ.le hw₀.le hframe) hew

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
