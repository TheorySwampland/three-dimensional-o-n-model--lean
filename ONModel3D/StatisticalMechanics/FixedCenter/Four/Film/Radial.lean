module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Film.Single

/-! For a single time node the radial part and the angular partitions
are exactly those of the profile with two families of leaf angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film

open Finset MeasureTheory PhaseDiagram Four.Stream
open LayerBridge.Capacity (exchange)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem radial_single (s : ℝ) (p : Profile N V E) : radial G s (single p) = G.rho s p := by
  rw [radial, core, Graph.rho, Graph.prefactor, cost_sum]
  simp_rw [pdf_single, piece_single]
  simp only [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, Real.exp_add, single]
  ring

theorem total_single (s : ℝ) (p : Profile N V E) (l : Bool) (t : E → ℝ) :
    total G s (single p) l t = Five.Angular.Z (Leaf.src G.u G.v) (Leaf.dst V)
      (G.branchRate s p l) (Leaf.bias t) 1 := by
  rw [total, terminal_single, rate_single, Chain.Z_leaf]
  rfl

theorem total_log_single (s : ℝ) (p : Profile N V E) (l : Bool) (t : E → ℝ) :
    Real.log (total G s (single p) l t) =
      Leaf.logZ G.u G.v (G.α p l) t s (fun i => p.2 (i,l)) := by
  rw [total_single]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Film
end
