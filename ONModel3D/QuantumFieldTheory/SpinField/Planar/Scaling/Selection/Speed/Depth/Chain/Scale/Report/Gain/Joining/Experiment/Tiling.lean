module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Readers

/-! Distinct physical tiles give separated supports. The readers may vary
across distant cells and only the central chart has to agree exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Joining.Shield.Layer (Pixel)

open Stress.Fixed.Construction.Mesh.Root.Block (tile_unique)

namespace Readers

def tiled (position : Pixel R → Site) (P : Pixel R → Sensor B 0 ℓ)
    (hp : Function.Injective position) (hs : ∀ z, tile 0 ℓ (position z) ⊆ R.region) :
    Readers R B where
  pins z := tile 0 ℓ (position z)
  inside := hs
  disjoint _ _ _ h₁ h₂ := hp (tile_unique h₁ h₂)
  law z σ := (P z).read σ (position z)
  measurable z := (P z).measurable _
  support z σ τ he := by
    ext y
    exact (P z).support (position z) y he

omit [Nonempty B] in
theorem tiled_agrees {position : Pixel R → Site} {Q : Pixel R → Sensor B 0 ℓ}
    {hp : Function.Injective position} {hs : ∀ z, tile 0 ℓ (position z) ⊆ R.region}
    (h : ∀ hz : z ∈ R.leaf, ∀ d : ↥(box m), position (⟨z,hz⟩,d) = child m z d ∧
      Q (⟨z,hz⟩,d) = P) :
    (tiled position Q hp hs).Agrees P z := by
  intro hz d
  obtain ⟨h₁,h₂⟩ := h hz d
  change tile 0 ℓ (child m z d) ⊆ tile 0 ℓ (position (⟨z,hz⟩,d)) ∧
    ∀ σ, (Q (⟨z,hz⟩,d)).read σ (position (⟨z,hz⟩,d)) = _
  rw [h₁,h₂]
  exact ⟨Subset.rfl,fun _ => rfl⟩

end Readers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
