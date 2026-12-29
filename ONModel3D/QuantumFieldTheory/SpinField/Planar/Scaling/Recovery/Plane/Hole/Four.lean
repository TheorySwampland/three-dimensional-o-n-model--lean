module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Localization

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

open Scaling.Equator.Loop.Time.Light.Plane (read placement vacuumPhysical)
open StatisticalMechanics Finset
open Rectangle (Side hole collar coord)
open Rectangle.Side

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (L : Light.Plane.physical hν hv (ht.mono_left hu) →L[ℂ]
      Light.Plane.physical hν hv (ht.mono_left hu))
    (hL : ∀ x y, ⟪x,L y⟫ = ⟪L x,y⟫)
    (h₁ : placement hν hv (ht.mono_left hu) (L (vacuumPhysical hν hv (ht.mono_left hu))) =
      physical r hν hS ha hl hn hu hv (realVector h hh))
    (h₂' : placement hν hv (ht.mono_left hu) (L (L (vacuumPhysical hν hv (ht.mono_left hu)))) =
      physical r hν hS ha hl hn hu hv (realVector h₂ hh₂))

    {u v : ℂ} {δ M w : ℝ}
    (hord : ∀ d, coord u d ≤ coord v d) (hw : 0 < w)
    (hδ : w ≤ δ) (hM : w ≤ 1)
    (hframe : ∀ d, -M ≤ coord u d - δ ∧ coord v d + δ ≤ M)

local notation "R" => (fun i => (Subtype.val (a i))⁻¹)
local notation "Y" => hole R u v δ M w
local notation "Z" => collar R u v δ M w
local notation "Ω" => vacuumPhysical hν hv (ht.mono_left hu)

include hL h₁ h₂' he hb hsq hord hw hδ hM hframe

/-- The three two-column products for a framed rectangle suffice for
strong approximation on its enlarged inner box, exterior and two seams. -/
theorem four
    (hc : ∀ j, Commute L (Light.Plane.read hν hv (ht.mono_left hu) (Layer.localOp Y Z j)))
    (hTop : Layer.both hν hv (ht.mono_left hu) Y Z (L Ω) top {bottom,left,right})
    (hBottom : Layer.both hν hv (ht.mono_left hu) Y Z (L Ω) bottom {left,right})
    (hLeft : Layer.both hν hv (ht.mono_left hu) Y Z (L Ω) left {right}) :
    ∃ y : ℕ → Lp ℝ 2 ρ,
      (∀ i, y i ∈ lpMeas ℝ ℝ
        ((Cell.information (Seam.lattice a u v δ M w i)).comap (π i)) 2 ρ) ∧
      Tendsto y U (𝓝 (Transport.embed r.field h)) := by
  have hdist : Tendsto R U atTop := by
    refine (Real.tendsto_exp_atTop.comp (ht.mono_left hu)).congr fun i => ?_
    simp only [Function.comp_apply,he,inv_inv]
  have hd := hw.trans_le hδ
  have hsep := Rectangle.eventually_separated (M := M) hdist hord hd hw
  have hroom := Rectangle.eventually_room hdist hord hd.le hw.le hframe
  have hchain := Rectangle.chain hν hv (ht.mono_left hu) Y Z (L Ω) hTop hBottom hLeft
  have eq := Layer.match_elements hν hv (ht.mono_left hu) Y Z L rfl hc hchain hL rfl
  rw [h₁,h₂'] at eq
  exact localization r hν hS ha hl hn hu hv hh hh₂ hb hsq Y Z
    (Seam.lattice a u v δ M w) (Seam.place_of_not_mem a hw.le hδ hM)
    (div_pos hw (by norm_num : (0:ℝ)<3)) hdist hsep hroom eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole
end
