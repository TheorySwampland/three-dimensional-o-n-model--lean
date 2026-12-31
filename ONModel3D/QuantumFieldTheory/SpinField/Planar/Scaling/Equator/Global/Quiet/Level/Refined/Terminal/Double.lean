module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Estimate

/-! A two-cut estimate allows an auxiliary middle region depending on the fixed latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Real
open Latitude (belt)
open Bow (Bounds Readout Listed)

def Double (V : Readout) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (C : ℝ), 1 ≤ C → ∀ ν > (0:ℝ),
    ∃ μ ∈ Ioo (0:ℝ) ν, ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ h ∈ Ioc (0:ℝ) ε, ∀ l : ℝ, h^(1-μ) ≤ l →
        ∀ F E : ℝ × ℝ → Set ℂ, Listed t F → Listed t E →
        (∀ θ ∈ belt, ∃ I : ℝ → Set ℂ,
          Cut n C θ h l (fun r => F (θ,r)) I ∧ Cut n C θ h l I (fun r => E (θ,r))) →
          Bounds (D*h^(1+σ)) (fun z => V z (E z) - V z (F z))

theorem Cut.left {n : ℕ} {C θ h l : ℝ} {F E : ℝ → Set ℂ} (d : Cut n C θ h l F E) :
    Cut n C θ h l F F := by
  obtain ⟨m,u,v,e,hu,hv,f⟩ := d
  have h₁ := fun r (hr : r ∈ Latitude.widths) => (m.inside r hr).1.trans (m.inside r hr).2
  obtain ⟨p,hp,hq⟩ := m.tip
  refine ⟨⟨fun r hr => ⟨(m.shape r hr).1,(m.shape r hr).1⟩,
    fun r hr => ⟨Subset.rfl,h₁ r hr⟩,?_,p,hp,?_⟩,u,v,e,hu,hv,?_⟩
  · intro r hr s hs h
    exact (Set.image_mono (m.inside r hr).1).trans (m.later r hr s hs h)
  · intro r hr
    exact fun _ hz => hq r hr ⟨Set.image_mono (m.inside r hr).1 hz.1,hz.2⟩
  intro r hr
  obtain ⟨z,i,j,hz,hh⟩ := f r hr
  have hs : view θ r (F r) ⊆ view θ r (E r) := Set.image_mono (m.inside r hr).1
  have he : face e (view θ r (F r)) (view θ r (E r)) ⊆ face e (view θ r (F r)) (view θ r (F r)) ∧
      face e (view θ r (F r)) (view θ r (F r)) ⊆ face e (view θ r (E r)) (view θ r (F r)) := by
    cases e
    · exact ⟨compl_subset_compl.mpr hs,Subset.rfl⟩
    exact ⟨Subset.rfl,hs⟩
  exact ⟨z,i,j,fun _ h => hz ⟨hs h.1,h.2⟩,hh.visible,hh.close,hh.supports,
    fun y hy h => ⟨fun k => he.1 ((hh.outside y hy h).1 k),
      fun k h' => (hh.outside y hy h).2 k (he.2 h')⟩,
    fun y hy => ⟨fun k => he.1 ((hh.central y hy).1 k),
      fun k h' => (hh.central y hy).2 k (he.2 h')⟩⟩

theorem Double.single {V : Readout} {t : ℝ × ℝ → ℝ} (d : Double V t) : Estimate V t := by
  intro n C hC ν hν
  obtain ⟨μ,hμ,D,hD,σ,hσ,ε,hε,h⟩ := d n C hC ν hν
  exact ⟨μ,hμ,D,hD,σ,hσ,ε,hε,fun s hs l hl F E hf he hc =>
    h s hs l hl F E hf he fun θ hθ => ⟨_,(hc θ hθ).left,hc θ hθ⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
