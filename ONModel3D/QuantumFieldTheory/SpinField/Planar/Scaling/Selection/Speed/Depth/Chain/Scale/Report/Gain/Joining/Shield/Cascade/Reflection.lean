module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Proxy

/-! Reflecting the field involution interchanges the two sides. Only the second moment of the propagated representative enters the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Letter.Packet.Field.Annulus (Local Prediction within band)
open Recovery.Strong.Magnetic (info_mono)
open scoped RealInnerProductSpace

variable {P : FieldLaw 2} {r R : Spacing} {X Y U V Z F : Φ → ℝ}
    {a b η T : ℝ} {j : ℕ}

variable {θ : Φ → Φ}

theorem Mirror.swap (h : Mirror P r θ) (hx : Local r X) (hy : Local r Y) :
    (∫ ω, X ω * Y (θ ω) ∂P.toMeasure) = ∫ ω, Y ω * X (θ ω) ∂P.toMeasure := by
  have hm : Measurable (fun ω => Y ω * X (θ ω)) :=
    hy.measurable.mul (hx.measurable.comp h.law.measurable)
  have he := integral_map h.law.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := P.toMeasure.map θ))
  rw [h.law.map_eq] at he
  rw [he]
  exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [h.twice ω,mul_comm])

theorem Mirror.square_le (h : Mirror P r θ) (hu : Local r U) :
    (∫ ω, U ω * U (θ ω) ∂P.toMeasure) ≤ lpNorm U 2 P.toMeasure ^ 2 := by
  have hv : MemLp (U ∘ θ) 2 P.toMeasure := (hu.mem P 2).comp_measurePreserving h.law
  have he : lpNorm (U ∘ θ) 2 P.toMeasure = lpNorm U 2 P.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,
      eLpNorm_comp_measurePreserving (hu.mem P 2).aestronglyMeasurable h.law]
  exact (paired (hu.mem P 2) hv).trans_eq (by rw [he,sq])

theorem Proxy.reflected (h : Proxy P r X U) (hm : Mirror P r θ) :
    (∫ ω, X ω * X (θ ω) ∂P.toMeasure) ≤ lpNorm U 2 P.toMeasure ^ 2 := by
  have ho {Y} (hy : Local r Y) :
      (∫ ω, X ω * Y (θ ω) ∂P.toMeasure) = ∫ ω, U ω * Y (θ ω) ∂P.toMeasure := by
    obtain ⟨C,hC⟩ := hy.bounded
    exact h.outer (Y ∘ θ) (hm.support Y hy.inside) ⟨C,fun ω => hC _⟩
  rw [ho h.source,hm.swap h.localize h.source,ho h.localize]
  exact hm.square_le h.localize

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
