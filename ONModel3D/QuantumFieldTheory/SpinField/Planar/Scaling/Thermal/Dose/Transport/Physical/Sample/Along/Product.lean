module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic

/-! Propagate comparisons from an open rectangle to arbitrary real
displacements, using one variable at a time. No joint extension of
the lattice limits is needed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along


open Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → ι → E}

/-- The limiting line of a family of observations. -/
def Line (l : Filter ι) (F : ℝ → ι → E) : Prop :=
  ∃ f : ℝ → E, (∀ t, AnalyticAt ℝ f t) ∧ ∀ t, Tendsto (F t) l (𝓝 (f t))

namespace Line

theorem congr (hF : Line l F) (he : ∀ t, F t =ᶠ[l] G t) : Line l G := by
  obtain ⟨f,hf,hl⟩ := hF
  exact ⟨f,hf,fun t => (hl t).congr' (he t)⟩

theorem sub (hF : Line l F) (hG : Line l G) :
    Line l (fun t i => F t i - G t i) := by
  obtain ⟨f,hf,hl⟩ := hF
  obtain ⟨g,hg,hm⟩ := hG
  exact ⟨fun t => f t - g t,fun t => (hf t).sub (hg t),fun t => (hl t).sub (hm t)⟩

theorem add (hF : Line l F) (hG : Line l G) :
    Line l (fun t i => F t i + G t i) := by
  obtain ⟨f,hf,hl⟩ := hF
  obtain ⟨g,hg,hm⟩ := hG
  exact ⟨fun t => f t + g t,fun t => (hf t).add (hg t),fun t => (hl t).add (hm t)⟩

theorem scale (hF : Line l F) (s : ℝ) :
    Line l (fun t => F (s*t)) := by
  obtain ⟨f,hf,hl⟩ := hF
  exact ⟨fun t => f (s*t),fun t => (hf (s*t)).comp (f := fun u => s*u)
    (analyticAt_const.mul analyticAt_id),fun t => hl _⟩

theorem components {F : ℝ → ι → ℂ}
    (hr : Line l (fun t i => (F t i).re))
    (hi : Line l (fun t i => (F t i).im)) : Line l F := by
  obtain ⟨r,hr,hl⟩ := hr
  obtain ⟨s,hi,hm⟩ := hi
  refine ⟨fun t => (r t:ℂ) + (s t:ℂ)*Complex.I,?_,?_⟩
  · exact fun t => ((Complex.ofRealCLM.analyticAt _).comp (hr t)).add
      (((Complex.ofRealCLM.analyticAt _).comp (hi t)).mul analyticAt_const)
  intro t
  have h₁ := Complex.continuous_ofReal.continuousAt.tendsto.comp (hl t)
  have h₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp (hm t)
  exact (h₁.add (h₂.mul_const Complex.I)).congr fun i => Complex.re_add_im _

theorem continue_zero [l.NeBot] (hF : Line l F)
    {x : ℝ} (h : ∀ᶠ t in 𝓝 x, Tendsto (F t) l (𝓝 0)) (t : ℝ) :
    Tendsto (F t) l (𝓝 0) := by
  obtain ⟨f,hf,hl⟩ := hF
  have hz : f =ᶠ[𝓝 x] fun _ => 0 := h.mono fun s hs => tendsto_nhds_unique (hl s) hs
  have ha : AnalyticOnNhd ℝ f univ := fun s _ => hf s
  have he : f t = 0 := ha.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) hz (mem_univ _)
  exact he ▸ hl t

end Line

/-- Separate analytic limits in the displacement of each test. -/
structure Rectangle (l : Filter ι) (F : ℝ → ℝ → ι → E) : Prop where
  left : ∀ y, Line l (fun x => F x y)
  right : ∀ x, Line l (F x)

theorem Rectangle.compare [l.NeBot] {F G : ℝ → ℝ → ι → E}
    (hF : Rectangle l F) (hG : Rectangle l G) {s u v : ℝ}
    (he : ∀ᶠ x in 𝓝 u, ∀ᶠ y in 𝓝 v,
      Tendsto (fun i => G (s*x) (s*y) i - F x y i) l (𝓝 0)) :
    ∀ t w : ℝ, Tendsto (fun i => G (s*t) (s*w) i - F t w i) l (𝓝 0) := by
  intro t w
  have hv : ∀ᶠ x in 𝓝 u,
      Tendsto (fun i => G (s*x) (s*w) i - F x w i) l (𝓝 0) := by
    filter_upwards [he] with x hx
    exact (((hG.right (s*x)).scale s).sub (hF.right x)).continue_zero hx w
  exact (((hG.left (s*w)).scale s).sub (hF.left w)).continue_zero hv t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
