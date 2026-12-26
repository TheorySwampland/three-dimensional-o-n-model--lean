module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Read
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Projection

/-! Regularity of the record likelihood and its angular kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View

open Finset MeasureTheory PhaseDiagram Moderate
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Leaf (Side corner)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ}

open Large.Plane (place place_other)
open Four.Stream
open Four.Normal (parts)
variable (G : Graph N V E) {s : ℝ}


theorem continuous_α (l : Bool) : Continuous (fun p => G.α p l) :=
  continuous_pi fun i =>
    ((G.continuous_A (corner G.u G.v i) l).comp continuous_fst.fst).norm.mul
      ((continuous_apply _).comp continuous_fst.snd)

theorem continuous_rates (s : ℝ) : Continuous (Word.rates G s) := by
  refine continuous_pi fun ⟨l,i,a⟩ => ?_
  have h : Continuous fun p : Profile N V E => p.2 (i,l) :=
    (continuous_apply _).comp continuous_snd
  cases a
  · exact h.div_const s
  · exact ((continuous_apply i).comp (continuous_α G l)).mul h

theorem rates_record (s : ℝ) (q : Snapshot N V E) :
    Word.rates G s (record G s q) = Word.rates G s (G.profile s q) :=
  rates_clear G _ _

theorem nonneg (hs : 0 < s) (q : Snapshot N V E) (e : Word.Link E) :
    0 ≤ Word.rates G s (record G s q) e := by
  rw [rates_record]
  rcases e with ⟨l,i,_|_⟩ <;> simp only [Word.rates,Graph.branchRate,Leaf.strength,Graph.α,
    Graph.profile,Bool.false_eq_true,ite_false,ite_true] <;> positivity

theorem continuous_cost (s : ℝ) (e : E) :
    Continuous (fun p => G.radialCost s p e) := by
  have h (e : E) : Continuous (fun σ => G.exterior σ e) := by
    unfold Graph.exterior
    have := G.continuous_A
    fun_prop
  have := continuous_α G
  unfold Graph.radialCost
  fun_prop

variable [Fintype V] [Fintype E]

theorem continuous_rho (s : ℝ) : Continuous (G.rho s) :=
  continuous_const.mul (continuous_finsetSum _ fun e _ => continuous_cost G s e).rexp

theorem rho_pos (hs : 0 < s) (p : Profile N V E) : 0 < G.rho s p := by
  have hβ := G.pos
  have hZ := LeeYang.partition_pos G.continuous_H
  unfold Graph.rho Graph.prefactor
  positivity

theorem continuous_joint (s : ℝ) : Continuous (Function.uncurry (joint G s)) := by
  refine ((continuous_rho G s).comp continuous_fst).mul <| Continuous.rexp ?_
  exact continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp ((continuous_rates G s).comp continuous_fst)).mul
      (XY.realTest (Word.graph G e) 1 |>.continuous.comp continuous_snd)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.View
end
