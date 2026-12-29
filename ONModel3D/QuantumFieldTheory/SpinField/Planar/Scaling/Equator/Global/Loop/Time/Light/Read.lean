module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured

/-! # Finite purity rewrites the fee before the digit limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

theorem price_read (n : ℕ) {A C X : Finset Sweep.Site} (ha : A ⊆ Plane.layer n)
    (hx : X ⊆ Plane.layer n) (hd : Disjoint A X) :
    Arm.Opening.Finite.fee (Plane.record n ∅) A C X =
      reading (Plane.record n ∅) A C (Plane.layer n \ (A ∪ X)) := by
  have hp : PureOn (Plane.record n ∅) (Plane.layer n) := by
    simpa using (Plane.record_law n).pure ∅ (Finset.empty_subset _)
  have hi : Plane.record n ∅ (A ∪ (Plane.layer n \ (A ∪ X))) = Plane.record n ∅ X :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  have hj : Plane.record n ∅ (Plane.layer n \ (A ∪ X)) = Plane.record n ∅ (A ∪ X) :=
    hp _ _ (by grind [Finset.disjoint_left]) (by ext; grind)
  rw [Arm.Opening.Finite.fee,reading,hi,hj]
  ring

theorem tendsto_read (n : ℕ) (A C B : Finset Sweep.Site) :
    Tendsto (fun k => reading (Plane.stage (Plane.data (Plane.sample n)) (Plane.layer n) k ∅) A C B)
      atTop (𝓝 (reading (Plane.record n ∅) A C B)) :=
  ((Plane.tendsto_stage n ∅ (A ∪ C)).sub (Plane.tendsto_stage n ∅ C)).sub
    ((Plane.tendsto_stage n ∅ (A ∪ B)).sub (Plane.tendsto_stage n ∅ B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
