module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Sum

/-! Accumulate finitely many time-zero predictors without changing the
realization or the row thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross

open Critical Scaling MeasureTheory
open Block.Union.Extend (pull_sum)
open Selection.Letter.Packet.Field.Plane (zeroRecord)

local notation "Ω" => SpinConfiguration 2
variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2} {J : Type} [Fintype J]

theorem Test.sum {r : Realization ρ ν.toMeasure μ π G F}
    {X : J → Field 2 → ℝ} (h : ∀ i, Test r (X i)) :
    Test r (fun ω => ∑ i, X i ω) where
  initial n := memLp_finsetSum _ (fun i _ => (h i).initial n)
  final := memLp_finsetSum _ (fun i _ => (h i).final)
  direct := Block.Union.Extend.sum (fun i n => ((h i).initial n).comp_measurePreserving (r.mesh n))
    (fun i => (h i).final.comp_measurePreserving r.field) (fun i => (h i).direct)
  projected := by
    have ht := Block.Union.Extend.sum
      (fun i n => (((h i).initial n).condExp (m := face) one_le_two).comp_measurePreserving
        (r.mesh n))
      (fun i => ((h i).final.condExp (m := zeroRecord) one_le_two).comp_measurePreserving r.field)
      (fun i => (h i).projected)
    exact ht.congr (.of_forall fun n =>
      pull_sum (r.mesh n) face (fun i => (h i).initial n))
      (pull_sum r.field zeroRecord (fun i => (h i).final))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cross
end
