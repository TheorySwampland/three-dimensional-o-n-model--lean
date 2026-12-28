module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Sample

/-! # Ordered angular and translational derivatives of finite cell tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram

namespace Channels

variable {I : Type*} (W : I → Grid.Window) (ν : Grid.Law) (r : ℕ) (k ℓ : ℝ)
    (g : I → SpinGroup 3) (u : I → ℝ) (z x : I → Point 2)

theorem data : WindowData x
    (fun p : I × Fin 2 => (W p.1).channel ν r k ℓ (g p.1) (u p.1) (z p.1) none p.2)
    (fun i b j => (W i).channel ν r k ℓ (g i) (u i) (z i) (some b) j) where
  signal _ := Signal.continuous_field _ _ _
  rate _ _ _ := Signal.continuous_field _ _ _

def acceleration : Acceleration (data W ν r k ℓ g u z x) where
  change i a b j := sample ν r k ℓ (u i) (z i) j
    (secondFunction (W i) k (g i) (x i) (probe a) (probe b))
  commute i a b j := by
    rw [← map_sub, secondFunction_bracket, map_sum, WindowData.drive]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    rfl

end Channels

namespace Net

open Grid Grid.Net

variable (W : Grid.Window) (ν : Grid.Law) (H : Marks) (k : ℕ) (ℓ M : ℝ) (ω : Public H)

theorem netData : WindowData (table W ν H k ℓ M ω).pos (table W ν H k ℓ M ω).signal
    (table W ν H k ℓ M ω).velocity :=
  Channels.data (fun _ => W) ν (reach ℓ M) k ℓ (fun _ => ω.2.1)
    (fun i : Index k M => H.height ω.2.2 i) (fun i => Grid.Net.center k ℓ ω.1 ω.2.1 i)
    (fun i => Grid.turn ω.2.1 (relative k i))

def netAcceleration : Acceleration (netData W ν H k ℓ M ω) :=
  Channels.acceleration (fun _ => W) ν (reach ℓ M) k ℓ (fun _ => ω.2.1)
    (fun i : Index k M => H.height ω.2.2 i) (fun i => Grid.Net.center k ℓ ω.1 ω.2.1 i)
    (fun i => Grid.turn ω.2.1 (relative k i))

def netOrdered (y : Index k M × Fin 2 → ℝ) :
    Ordered (Chain.Table.ofPosterior (table W ν H k ℓ M ω).pos ν
      (table W ν H k ℓ M ω).signal (table W ν H k ℓ M ω).velocity y) :=
  (netAcceleration W ν H k ℓ M ω).ordered ν y

end Net

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
