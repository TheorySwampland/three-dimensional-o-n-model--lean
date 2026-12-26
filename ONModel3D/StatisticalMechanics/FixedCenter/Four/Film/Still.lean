module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Radial

/-! Identify a single complex observation with the path of length one.
Absolute leaf phases become relative increments in this representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

def still (x : Scene N V E) : Path N V E 1 := (x.1, fun i _ => x.2 i)

def angles (θ : Table V E → Circle) (j : Frame V E 1) :=
  Chain.angleDiff (fun v => θ (j.1,v)) j.2

theorem point_single (r : ℝ) (ω : Fin 1 → Circle) (j : Fin 1) :
    Polar.points (fun _ => r) ω j = (r : ℂ) * ω 0 := by
  rw [Subsingleton.elim j 0, Polar.points, Polar.phase_eq]
  simp [Polar.prev]

theorem density_single (s : ℝ) (D Z : ℂ) :
    Polar.density s D (m := 1) (fun _ => Z) = Normal.pdf s (1 + (s:ℂ)*D) Z := by
  rw [Polar.density, Fintype.prod_unique, Polar.increment]
  have he : (default : Fin 1) = 0 := rfl
  rw [he, Polar.prev, dite_eq_left (show (0 : Fin 1).val = 0 from rfl), Normal.pdf, Normal.pdf, sub_sub]

variable (G : Graph N V E)

theorem film_single (p : Profile N V E) (θ : Table V E → Circle) :
    G.film (single p) (angles θ) = still (G.shot p θ) := by
  refine Prod.ext rfl ?_
  funext i j
  exact point_single (p.2 i) (fun l => angles θ (i.2,.inr (i.1,l))) j

theorem k_still (x : Scene N V E) (l : Bool) :
    G.k (still x) l = fun i => G.amp x.1 l i * ‖x.2 (i,l)‖ := by
  funext i
  simp [Graph.k, Polar.last, still]

theorem innerRate_still (s : ℝ) (x : Scene N V E) (l : Bool) :
    innerRate s (still x) l = fun a => ‖x.2 (a.1,l)‖ / s := by
  funext a
  rcases a with ⟨i,j⟩
  rw [Subsingleton.elim j 0]
  simp [innerRate, still, Polar.rate, Polar.prev]

variable [Fintype V] [Fintype E]

theorem pathDensity_still (s : ℝ) (x : Scene N V E) :
    G.pathDensity s (still x) = G.sceneDensity s x := by
  simp only [Graph.pathDensity, still, density_single, Graph.sceneDensity]

omit [Fintype V] in
theorem boost_still (t : E → ℝ) (x : Scene N V E) :
    G.boost t (still x) = ∏ i, G.factor t x.1 x.2 i := by
  simp [Graph.boost, still, Polar.last]

theorem ratio_still {s : ℝ} (hs : 0 < s) (t : E → ℝ) (x : Scene N V E) :
    G.ratio s t (still x) =
      Real.exp (Leaf.gain G.u G.v (G.amp x.1 true) t s (fun i => ‖x.2 (i,true)‖)) := by
  rw [Graph.ratio, k_still, innerRate_still]
  exact Chain.ratio_leaf G.u G.v (fun _ => norm_nonneg _) t hs (fun _ => norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
