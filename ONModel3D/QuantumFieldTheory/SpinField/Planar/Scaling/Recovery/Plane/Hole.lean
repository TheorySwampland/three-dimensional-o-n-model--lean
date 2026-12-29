module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Sector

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

open Rectangle.Side

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable (L : Light.Plane.physical hν hv (ht.mono_left hu) →L[ℂ] Light.Plane.physical hν hv (ht.mono_left hu))
    (hL : ∀ x y : Light.Plane.physical hν hv (ht.mono_left hu), ⟪x,L y⟫ = ⟪L x,y⟫)
    (h₁ : L ((Embedding.sector r hν hS ha hl hn hu hv ht he) (vacuum μ)) = (Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h hh))
    (h₂' : L ((Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h hh)) = (Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h₂ hh₂))

private theorem placed (x : space μ) :
    Light.Plane.placement hν hv (ht.mono_left hu) ((Embedding.sector r hν hS ha hl hn hu hv ht he) x) = physical r hν hS ha hl hn hu hv x := rfl

include hL h₁ h₂'

set_option maxHeartbeats 1200000 in
private theorem matched (M w : ℝ)
    (hc : ∀ j, Commute L (Light.Plane.read hν hv (ht.mono_left hu)
      (Layer.localOp (hole R u v δ M w) (collar R u v δ M w) j)))
    (hm : Layer.Chain hν hv (ht.mono_left hu) (hole R u v δ M w) (collar R u v δ M w)
      ((Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h hh)) univ) :
    let T := Light.Ultra.operator V (Layer.joint (hole R u v δ M w) (collar R u v δ M w) univ)
    let j := physical r hν hS ha hl hn hu hv
    ⟪j (realVector h hh), T (j (realVector h hh))⟫ =
      ⟪j (realVector h₂ hh₂), T (Light.Ultra.vector V Light.Wave.state)⟫ := by
  dsimp only
  rw [← placed r hν hS ha hl hn hu hv ht he,← placed r hν hS ha hl hn hu hv ht he]
  exact Layer.match_elements hν hv (ht.mono_left hu) (hole R u v δ M w) (collar R u v δ M w)
    L ((congrArg L (Embedding.sector_vacuum r hν hS ha hl hn hu hv ht he).symm).trans h₁)
    hc hm hL h₂'

set_option maxHeartbeats 1200000 in
include hre him hB hδ hb hsq in

/-- Strong recovery in every enlarged rectangle from the two thin
operator identities, the four individual commutations and three
products tested on the vacuum and the first magnetic column. -/
theorem interior
    (hp : ∀ᶠ M : ℝ in atTop, ∀ᶠ w : ℝ in 𝓝[>] 0,
      let Y := hole R u v δ M w
      let Z := collar R u v δ M w
      let η := (Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h hh)
      (∀ j, Commute L (Light.Plane.read hν hv (ht.mono_left hu) (Layer.localOp Y Z j))) ∧
      Layer.both hν hv (ht.mono_left hu) Y Z η top {bottom,left,right} ∧
      Layer.both hν hv (ht.mono_left hu) Y Z η bottom {left,right} ∧
      Layer.both hν hv (ht.mono_left hu) Y Z η left {right}) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ
        ((Cell.information (Reduce.center (a i) u v δ)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  refine interior_of_matrix r hν hS ha hl hn hu hv hh hh₂ hb hsq hre him hB hδ ?_
  filter_upwards [hp] with M hM
  filter_upwards [hM] with w hw
  exact matched r hν hS ha hl hn hu hv hh hh₂ ht he L hL h₁ h₂' M w hw.1
    (Rectangle.chain hν hv (ht.mono_left hu) (hole R u v δ M w) (collar R u v δ M w)
      ((Embedding.sector r hν hS ha hl hn hu hv ht he) (realVector h hh)) hw.2.1 hw.2.2.1 hw.2.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
