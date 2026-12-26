module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Pool

/-! Lifting a bounded test of the original spin graph through either Gaussian observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ)

theorem test {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g : Base N V E × Y → ℂ} (hg : Integrable g (G.pool.prod ν))
    (he : ∀ q, (∫ y, g (q,y) ∂ν) = Endpoint.mark G t q 1)
    {F : (V → Spin N) → ℂ} (hF : Measurable F) (hb : ∀ σ, ‖F σ‖ ≤ B) :
    (∫ p, g p * F p.1.1 ∂G.pool.prod ν) = ∫ σ, bias G t σ * F σ ∂Record.law G.H := by
  have hi := hg.mul_bdd (hF.comp measurable_fst.fst).aestronglyMeasurable
    (ae_of_all _ fun z => hb z.1.1)
  have hx (q : Base N V E) : (∫ y, g (q,y) * F q.1 ∂ν) = Endpoint.mark G t q 1 * F q.1 := by
    rw [integral_mul_const,he]
  rw [integral_prod (fun p => g p * F p.1.1) hi]
  simp only [hx]
  exact pool G t F (hi.integral_prod_left.congr (ae_of_all _ hx))

theorem bounded {F : (V → Spin N) → ℝ} (hF : Continuous F) :
    ∃ C : ℝ, ∀ σ, ‖(F σ : ℂ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := Record.exists_bound hF
  exact ⟨C,fun σ => by simpa using hC σ⟩

theorem integral_tilt (F : (V → Spin N) → ℂ) :
    (∫ σ, F σ ∂Record.law G.H) =
      (∫ σ, F σ * (Real.exp (G.H σ) : ℂ) ∂prior V N) / (partition G.H : ℂ) := by
  rw [Record.law,integral_tilted,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [Complex.real_smul,Complex.ofReal_div,partition]
  ring

theorem lattice {F : (V → Spin N) → ℝ} (hF : Continuous F)
    (hv : Large.Plane.Visible G.axes.ab F) :
    (∫ σ, bias G t σ * (F σ : ℂ) ∂Record.law G.H) =
      ((mean G.H fun σ => localRatio G.a G.b G.u G.v (fun _ => G.β) 0 t σ * F σ : ℝ) : ℂ) := by
  have hx := Large.Plane.integral_twist (u := G.u) (v := G.v)
    G.axes.ab (fun _ => G.pos.le) (h := 0) (fun _ => le_rfl)
    (Large.Plane.visible_zero G.axes.ab) continuous_const t
    (F := fun σ => (F σ : ℂ))
    (Complex.continuous_ofReal.comp hF) (fun σ z => congrArg Complex.ofReal (hv σ z))
  rw [Large.Plane.energy_exchange] at hx
  rw [integral_tilt]
  unfold bias Graph.H
  rw [hx,mean,Complex.ofReal_div,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
