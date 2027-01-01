module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Germ
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Vanishing on an interval of the real parameter gives
vanishing on a disk for the complexified update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Form (f : ℝ → E → F) (g : ℂ → Hull E → Hull F) : Prop where
  analytic : AnalyticAt ℂ (Function.uncurry g) 0
  read : ∀ t : ℝ, ∀ x, g t (embed E x) = embed F (f t x)

variable {f : ℝ → E → F} {g : ℂ → Hull E → Hull F}

theorem form [CompleteSpace F] (hf : AnalyticAt ℝ (Function.uncurry f) 0) :
    ∃ g, Form f g := by
  obtain ⟨u,hu,he⟩ := extend_germ hf
  refine ⟨fun t z => u (join E (t,z)),?_,fun t x => ?_⟩
  · have h : AnalyticAt ℂ u (join E 0) := by rw [map_zero]; exact hu
    exact h.comp (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ × Hull E) (F := Hull (ℝ × E)) (join E) 0)
  rw [join_embed]
  exact he (t,x)

theorem Form.origin (h : Form f g) (hz : f 0 0 = 0) : g 0 0 = 0 := by
  simpa only [ofReal_zero,map_zero,hz] using h.read 0 0

theorem Form.axis (h : Form f g) (hz : ∀ᶠ t in 𝓝 (0:ℝ), f t 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), g t 0 = 0 := by
  let i := ContinuousLinearMap.inl ℂ ℂ (Hull E)
  have hh : AnalyticAt ℂ (Function.uncurry g) (i 0) := by rw [map_zero]; exact h.analytic
  have ha : AnalyticAt ℂ (fun t => g t 0) 0 := hh.comp (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := ℂ × Hull E) i 0)
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (show Set.MapsTo (fun x : ℝ => (x:ℂ)) ({0}ᶜ) ({((0:ℝ):ℂ)}ᶜ) from
          fun x hx => by simpa using hx) :
        Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0:ℝ):ℂ)))
  apply ha.frequently_zero_iff_eventually_zero.mp
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with t ht
  simpa only [map_zero,ht] using h.read t 0


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
