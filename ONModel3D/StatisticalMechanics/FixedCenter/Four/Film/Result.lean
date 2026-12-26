module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Shot

/-! Angular reduction at arbitrary mesh size and its single-observation
specialization. The latter tilt is exactly the exponential of the leaf gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) {s : ℝ} {p : Profile N V E}

theorem ratio_single (hs : 0 < s) (hp : Positive p) (t : E → ℝ)
    (θ : Frame V E 1 → Circle) :
    G.ratio s t (G.film (single p) θ) =
      Real.exp (Leaf.gain G.u G.v (G.α p true) t s (fun i => p.2 (i,true))) := by
  rw [Graph.ratio, k_film G (supported_single hp), innerRate_film G s (supported_single hp),
    terminal_single, rate_single]
  have ha : 0 ≤ G.α p true := fun i => mul_nonneg (norm_nonneg _) (hp.1 _).le
  exact Chain.ratio_leaf G.u G.v ha t hs (fun i => (hp.2 (i,true)).le)

theorem integral_single (hs : 0 < s) (hp : Positive p) (t : E → ℝ) :
    (∫ θ, (G.pathDensity s (G.film (single p) θ) : ℂ) * G.boost t (G.film (single p) θ)
        ∂XY.product (Frame V E 1)) =
      ((∫ θ, G.pathDensity s (G.film (single p) θ) ∂XY.product (Frame V E 1)) *
        Real.exp (Leaf.gain G.u G.v (G.α p true) t s (fun i => p.2 (i,true))) : ℝ) := by
  rw [integral_ratio G hs (supported_single hp) t, integral_complex_ofReal]
  simp_rw [ratio_single G hs hp t]
  rw [integral_mul_const]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
