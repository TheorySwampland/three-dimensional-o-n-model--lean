module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Estimate.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Estimate.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Fragment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! One observation budget covers an old diagram identified by
its retained letters, or a translated diagram with boundedly many
items. These are the two sources of the physical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate

open Network WordJet
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Mark (Space Book)
open QFTInfra.Foundation (Point)
open Meet.Resolvent (Sequence)
open Meet (window)
open Selection.Reference (Expansion)
open Exterior.Measured.Gram (localize)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Request (s : F.Solvable ι N r o V) (b : Book κ) (α : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (w : ℕ → ℝ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (ε B : ℝ) (k M K : ℕ) (C : ℝ) (M' P₀ t j : ℕ) : Prop where
  ordinary : ∀ {t₀ : F.Tone} {n P l : ℕ} {x : X} {p : Hulled}
    {L : Space Direction →ₗ[Direction] Direction} {δ D : ℝ} {T : Finset Signal.Mark},
    k ≤ n → ‖x‖ ≤ 1 → P₀ ≤ P → C * window w t ≤ D →
    F.size t₀ ≤ B * window w t → Measure.Tracked F b t₀.val.val p.1 K →
    Inside N t₀ 0 0 (B * window w t) p l δ →
    L 1 = 1 → Measure.Applied w b L o α R q t x k M' t₀ ε j p.2.1 δ D P →
    Limb.Pinned t₀ mark U t j x p.2.1 δ T L → Refine.pins t₀ j 0 0 N.finer p ⊆ T →
    Value s b α R q t n k x 0 p l L (w t^M)
  relative : ∀ {t₀ : F.Tone} {n P l : ℕ} {x : X} {p : Hulled} {z : Point 2} {a : ℤ}
    {L : Space Direction →ₗ[Direction] Direction} {δ D : ℝ} {T : Finset Signal.Mark},
    k ≤ n → ‖x‖ ≤ 1 → P₀ ≤ P → C * window w t ≤ D →
    p.1.1 ≤ K → Inside N t₀ z a (B * window w t) p l δ →
    L 1 = 1 → Measure.Applied w b L o α R q t x k M' t₀ ε j
      (z + F.period^a • p.2.1) δ D P →
    Limb.Pinned t₀ mark U t j x (z + F.period^a • p.2.1) δ T L →
    Refine.pins t₀ j z a N.finer p ⊆ T →
    Value s b α R q t n k x a p l (localize L (z,F.tone a)) (w t^M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate
end
