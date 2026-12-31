module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Uniform

/-! Share the trial constants across the seed transition and all later levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Filter Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem endpoint (a₀ a : Settings) (M' C₀ L₀ k₀ : ℕ) {K₀ c₀ : ℝ} {m : ℕ}
    (hb : 3 ≤ width m) (hK : 0 ≤ K₀) (hc : 0 < c₀) :
    ∃ K > (0:ℝ), ∃ k : ℕ, ∃ d > (0:ℝ),
      ∀ (p : Letters U) (F : ∀ s, Word U s → ℝ)
        (q : ℕ → Letters V) (G : ℕ → ∀ s, Word V s → ℝ)
        (v : Letters V) (f : ∀ s, Word V s → ℝ),
      Whole p F M' C₀ L₀ K₀ k₀ c₀ →
      Linked a₀ 0 p F (q 0) (G 0) →
      (∀ j, Linked a m (q j) (G j) (q (j+1)) (G (j+1))) →
      Words atTop q v → (∀ S x, 0 < entries v S x) →
      (∀ s y, Tendsto (fun j => G j s y) atTop (𝓝 (f s y))) →
      Homogeneous p → (∀ j, Homogeneous (q j)) → (∀ j S x, 0 < entries (q j) S x) →
      Profile v f K k d := by
  obtain ⟨M₁,hM₁,h₁⟩ := a₀.transfer 0
  obtain ⟨M₂,_,h₂⟩ := a.transfer m
  let M := max M' (max M₁ M₂)
  have hm : M' ≤ M := le_max_left _ _
  have hm₁ : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁,L₁,K₁,hK₁,c₁,hc₁,ht⟩ := h₁ M hm₁
  obtain ⟨C₂,L₂,K₂,_,c₂,hc₂,hs⟩ := h₂ M hm₂
  have hK' : 0 ≤ max K₁ K₂ := hK₁.trans (le_max_left _ _)
  obtain ⟨K,hK'',k,d,hd,hw⟩ := uniform_profile (U := U) (V := V) M' C₀ L₀
    (max C₁ C₂) (max L₁ L₂) (hM₁.trans hm₁) hb k₀ hK hK' hc (lt_min hc₁ hc₂)
  refine ⟨K,hK'',k,d,hd,?_⟩
  intro p F q G v f hseed hfirst hrest hq hv hf hp hh hpos
  refine hw p F q G v f hseed ?_ (fun j => ?_) hq hv hf hh hpos
  · exact (ht hm hp (hh 0) (hpos 0) hfirst).relax (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) hK' (min_le_left _ _)
  · exact (hs le_rfl (hh j) (hh (j+1)) (hpos (j+1)) (hrest j)).relax (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _) hK' (min_le_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
