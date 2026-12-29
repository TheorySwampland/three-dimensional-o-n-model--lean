module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Product

/-! Conditional independence on each side of the limit identifies the
predictor of a product of readings supported on opposite sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross

open Critical Scaling Filter MeasureTheory
open Strong.Magnetic (info info_le)
open Strong.Mesh (field)
open Block.Union.Extend (product_mem)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open NonGaussian (betaChi)

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {F : ℕ → Ω → Field 2} {X Y : Field 2 → ℝ}

theorem Test.square {r : Realization ρ ν.toMeasure μ π G F} (hx : Test r X) :
    Separation.Transfer.Square ρ (fun n => ν.toMeasure[X ∘ F n | face] ∘ π n)
      (μ.toMeasure[X | zeroRecord] ∘ G) :=
  ⟨(hx.final.condExp one_le_two).comp_measurePreserving r.field,
   fun n => ((hx.initial n).condExp one_le_two).comp_measurePreserving (r.mesh n),hx.projected⟩

theorem Test.product {r : Realization ρ ν.toMeasure μ π G (fun n => field S z (a n))}
    (hx : Test r X) (hy : Test r Y)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hm : Measurable[info future] X) (hk : Measurable[info past] Y)
    (hu : Separation.Boundary.Markov μ.toMeasure (info future) (info past) zeroRecord)
    (hb : ∀ ω, |X ω| ≤ 1) {C : ℝ} (hc : ∀ ω, |Y ω| ≤ C) :
    Test r (X * Y) := by
  have hm' : Measurable X := hm.mono (info_le _) le_rfl
  refine ⟨fun n => product_mem (hm'.comp (r.measurable n)) (fun _ => hb _) (hy.initial n),
    product_mem hm' hb hy.final,?_,?_⟩
  · exact hx.direct.mul hy.direct (fun n => (hx.initial n).comp_measurePreserving (r.mesh n))
      (hx.final.comp_measurePreserving r.field)
      (fun n => (hy.initial n).comp_measurePreserving (r.mesh n))
      (hy.final.comp_measurePreserving r.field) (fun _ _ => hb _) (.of_forall fun _ => hc _)
  have hp := multiply hx.square hy.square
    (fun n => (r.mesh n).quasiMeasurePreserving.ae
      (forecast_bound face_le (hx.initial n) (fun _ => hb _)))
    (r.field.quasiMeasurePreserving.ae (forecast_bound zeroRecord_le hy.final hc))
  refine hp.congr (.of_forall fun n => ?_) ?_
  · exact (r.mesh n).quasiMeasurePreserving.ae (Sides.forward.factor hν hS hm hk
      (hx.initial n) (hy.initial n)).symm
  exact r.field.quasiMeasurePreserving.ae (hu.factor X Y hm.stronglyMeasurable.aestronglyMeasurable
    hk.stronglyMeasurable.aestronglyMeasurable hx.final hy.final).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross
end
