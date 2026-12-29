module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior

open Critical Filter MeasureTheory Scaling Strong
open Footprint (planeLift)
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Scaling.Equator.Loop.Time
open Recovery.Plane.Embedding (realVector sector)
open Hole.Rectangle (hole collar)
open Hole.Rectangle.Side
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field F z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν F z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

/-- For each bounded rectangular reading and free mesh ultrafilter, a physical
insertion supplies the vacuum and reading actions, commutes with each side,
and admits the three successive product identifications. -/
def ChainInput : Prop :=
  ∀ (u v : ℂ), u.re ≤ v.re → u.im ≤ v.im → ∀ d : ℝ, 0 < d →
    ∀ (x x₂ : Lp ℝ 2 μ.toMeasure),
    ∀ (hx₀ : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
      (hx₂ : x₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
    x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v)) 2 μ.toMeasure →
    (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
    (⇑x₂ =ᵐ[μ.toMeasure] fun ω => (x ω)^2) →
    ∀ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop),
      ∃ (V : Ultrafilter Light.Index) (hV : (V : Filter Light.Index) ≤ Light.mesh U),
        let htU := ht.mono_left hU
        let J := sector R hν hF ha hl hn hU hV ht he
        ∃ L : Light.Plane.physical hν hV htU →L[ℂ] Light.Plane.physical hν hV htU,
          (∀ p q, ⟪p,L q⟫ = ⟪L p,q⟫) ∧
          L (J (vacuum μ)) = J (realVector x hx₀) ∧
          L (J (realVector x hx₀)) = J (realVector x₂ hx₂) ∧
          ∀ᶠ M : ℝ in atTop, ∀ᶠ w : ℝ in 𝓝[>] 0,
            let b := fun i => (a i).val⁻¹
            let Y := hole b u v d M w
            let Z := collar b u v d M w
            let η := J (realVector x hx₀)
            (∀ j, Commute L (Light.Plane.read hν hV htU (Hole.Layer.localOp Y Z j))) ∧
            Hole.Layer.both hν hV htU Y Z η top {bottom,left,right} ∧
            Hole.Layer.both hν hV htU Y Z η bottom {left,right} ∧
            Hole.Layer.both hν hV htU Y Z η left {right}

/-- Rectangular recovery from a physical insertion and the three
successive side product identifications. -/
theorem expands_of_chain (H : ChainInput R hν hF ha hl hn ht he) : Expands R := by
  intro u v hu hv d hd x hx hb U hU
  have hx₀ := lpMeas_mono μ.toMeasure (Footprint.germ_le_zeroRecord (Local.rectangle u v)) hx
  obtain ⟨x₂,hx₂,hsq⟩ := square_reading hx₀ hb
  obtain ⟨V,hV,L,hL,h₁,h₂,hprod⟩ := H u v hu hv d hd x x₂ hx₀ hx₂ hx hb hsq U hU
  exact Hole.interior R hν hF ha hl hn hU hV hx₀ hx₂ hb hsq hu hv hx hd ht he L hL h₁ h₂ hprod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior
end
