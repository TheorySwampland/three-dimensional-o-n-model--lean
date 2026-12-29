module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Update

/-! A single update followed by deletion of a concentric shell.
The comparison constant does not depend on the fractional moment
order or the choice of exterior weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def wall (t : ℕ) := neighborhood (box (2*t)) \ box (2*t)

def Passage (K : ℝ) : Prop :=
  ∀ (b : Length.Band) (t : ℕ), 1 ≤ t →
    ∀ F G W : Ω → ℝ, Continuous F → Continuous G → Continuous W →
    (∀ σ, 0 ≤ G σ) → (∀ σ, 0 ≤ W σ) →
    DependsOn G (wall t : Set Site) → DependsOn W (wall (256*t) : Set Site) →
    (∀ σ, F σ ≤ ∫ τ, G τ ∂(updateLaw b (box (2*(256*t))) σ).toMeasure) →
    ∀ k : ℕ, 2 ≤ k →
    (∫ σ, (Real.sqrt (F σ))^k * W σ ∂(Spatial.reference b (256*t) 0).toMeasure) ≤
      K * (∫ σ, (Real.sqrt (G σ))^k ∂(Spatial.reference b t 0).toMeasure) *
        (∫ σ, W σ ∂(outer b t).toMeasure)

theorem passage (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ Passage K := by
  obtain ⟨K,hK,h⟩ := cut ht
  refine ⟨K,hK,?_⟩
  intro b t ht F G W hf hg hw hn hp hl hs he k hk
  have hu := Spatial.updates (b := b) (show 1 ≤ 256*t by omega) 0
  rw [centered] at hu
  have ho : DependsOn W (box (2*(256*t)) : Set Site)ᶜ :=
    hs.mono (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  refine (weighted hu hk hf hg hw hn hp ho he).trans ?_
  have hl' : Tower.wall t ⊆ box (32*t) :=
    Finset.sdiff_subset.trans ((Critical.Activation.neighborhood_box _).trans
      (Critical.Cut.box_subset (by omega)))
  have hs' : Tower.wall (256*t) ⊆ box (128*(256*t)) \ box (256*t) :=
    Finset.sdiff_subset_sdiff ((Critical.Activation.neighborhood_box _).trans
      (Critical.Cut.box_subset (by omega))) (Critical.Cut.box_subset (by omega))
  exact h b t ht _ W (hg.sqrt.pow k) hw (fun _ => pow_nonneg (Real.sqrt_nonneg _) _) hp
    (fun _ _ hx => congrArg (fun a => (Real.sqrt a)^k)
      (hl (fun i hi => hx i (hl' hi)))) (hs.mono (by simpa only [Finset.coe_sdiff] using Finset.coe_subset.mpr hs'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
