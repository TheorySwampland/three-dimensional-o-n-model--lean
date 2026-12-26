module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Lifted.Scene

/-! The marginal of the discrete tilt on the original record, for arbitrarily many or just one observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

def original : (V → Spin N) → ℝ :=
  localRatio G.a G.b G.u G.v (fun _ => G.β) 0 t

def gain := Large.gain G.u G.v (fun _ => G.β) G.a G.b G.H t

def weight (Δ : ℝ) (ω : World N V E m) := G.ratio Δ t (G.path Δ ω)

variable {F : (V → Spin N) → ℝ}

theorem path (hΔ : 0 < Δ)
    (hi : Integrable (fun ω => G.boost t (G.path Δ ω)) (G.law m Δ))
    (hF : Continuous F) (ha : Large.Plane.Visible G.axes.ab F)
    (hb : Large.Plane.Visible G.axes.cd F) :
    (∫ ω, weight G t Δ ω * F ω.1.1 ∂G.law m Δ) =
      mean G.H (fun σ => original G t σ * F σ) := by
  obtain ⟨L,hL⟩ := bounded hF
  let f (z : Stream.Path N V E m) : ℂ := F z.1.1
  have hc : Measurable f :=
    (Complex.continuous_ofReal.comp hF).measurable.comp measurable_fst.fst
  have he (r : History N V E m) (θ) : f (G.film r θ) = f (G.film r 1) := by
    simp only [f,Graph.film,Graph.pose,hb _ _,ha _ _]
  have hp := Lifted.path G t hΔ hi hc (fun z => hL z.1.1) (fun r _ => he r)
  have hu := test G t hi (steps G t hΔ m) (Complex.continuous_ofReal.comp hF).measurable hL
  have h := hp.symm.trans (hu.trans (lattice G t hF ha))
  exact Complex.ofReal_injective <| by
    rw [← integral_complex_ofReal]
    simpa only [weight,Complex.ofReal_mul,f,Graph.path,original] using h

theorem scene (hs : 0 < s)
    (hi : Integrable (fun ω => Endpoint.sceneBoost G t (G.scatter s ω)) (G.snap s))
    (hF : Continuous F) (ha : Large.Plane.Visible G.axes.ab F)
    (hb : Large.Plane.Visible G.axes.cd F) :
    (∫ ω, Real.exp (G.gain t s ω) * F ω.1.1 ∂G.snap s) =
      mean G.H (fun σ => original G t σ * F σ) := by
  obtain ⟨L,hL⟩ := bounded hF
  let f (z : Scene N V E) : ℂ := F z.1.1
  have hc : Measurable f :=
    (Complex.continuous_ofReal.comp hF).measurable.comp measurable_fst.fst
  have he (r : Profile N V E) (θ) : f (G.shot r θ) = f (G.shot r 1) := by
    simp only [f,Graph.shot,Graph.pose,hb _ _,ha _ _]
  have hp := Lifted.scene G t hs hi hc (fun z => hL z.1.1) (fun r _ => he r)
  have hu := test G t hi (step G t hs.le) (Complex.continuous_ofReal.comp hF).measurable hL
  have h := hp.symm.trans (hu.trans (lattice G t hF ha))
  exact Complex.ofReal_injective <| by
    rw [← integral_complex_ofReal]
    simpa only [Complex.ofReal_mul,f,Graph.scatter,original] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
