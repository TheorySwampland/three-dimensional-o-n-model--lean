module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Remote
import Mathlib.Tactic.Linarith

/-! One physical split has both a regular whole exterior and a
distant bounded test. Its full controlled region fits inside the
rounded lattice square, with a margin independent of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Critical Filter MeasureTheory StatisticalMechanics Set Metric
open NonGaussian (betaChi)
open Equator.Loop.Time.Lower.Frame (Halo holes_physical group_singleton)
open Equator.Plane.Bridge (Config)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm (Regular)
open Planar.Recovery.Plane.Arm.Product.Physical (Holes)
open Planar.Recovery.Plane.Arm.Product.Reset (Ringed)
open scoped Topology Classical

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {s b : ℝ} {F : Finset ℂ}

open Equator.Loop.Time.Lower.Contact (openSquare)
open Annulus (Exhaustion)

structure Drawing (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (b : ℝ) (X Y : Set ℂ) : Prop where
  exhaust : Exhaustion ρ ν μ π G a X Y
  contains : closedBall (0:ℂ) b ⊆ X
  bound : Yᶜ ⊆ openSquare 0 (15*b/8)
  auxiliary : ∃ B R D E : Set ℂ, Holes ρ ν μ π G a X B (X ∪ Y)ᶜ R D E

include r hν hS ha hl hn hW ht he in
theorem exists_drawing (hb : 0 < b) :
    ∃ X Y : Set ℂ, Drawing ρ ν μ π G a b X Y := by
  obtain ⟨F,hf⟩ := exists_cover hb
  obtain ⟨u,hu,hs,hv,hj⟩ := simultaneous hb μ hf
  let X := (innerHalo hb).hole u
  let Y := outside hb F u
  have hr : Regular ρ ν μ π G a (X ∪ Y) := regular_joint r hν hS ha hl hn hW ht he hs
  have hi := inner_contains hb hu
  have hm := margin hb hu hf
  have hy := outside_open hb hu hf
  have hap := outside_apart hb hu hf
  obtain ⟨B,R,D,E,h⟩ := control r hν hS ha hl hn hW ht he hb hu hv hy hap hm hr
  refine ⟨X,Y,⟨?_,hi,hm,B,R,D,E,h⟩⟩
  refine ⟨h.first.open_hole,h.nonempty_first,h.first.bounded_hole,hy,outside_present hb hu hf,
    hap,h.first.bounded_ring,h.regular_first,hr,?_⟩
  intro m
  obtain ⟨J,hJ,hp⟩ := hj m
  obtain ⟨C,T,P,Q,hq⟩ := bounded_pair r hν hS ha hl hn hW ht he hp
  obtain ⟨hsub,hout⟩ := annex hb hu hf hJ
  exact ⟨_,C,T,P,Q,hsub,hout,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
