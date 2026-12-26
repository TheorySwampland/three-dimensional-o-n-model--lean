module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope.Upper
import Mathlib.Tactic

/-! At the formal zero node all central strengths vanish. Conservation at
each leaf therefore forces zero net flow, independently of the tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope

open MeasureTheory Filter Four.Stream
open Leaf (Side)
open Five.Change (Moment)

open PhaseDiagram Finset Five.Angular

variable {E V : Type} [Fintype E] {u v : E → V}
  {J : Leaf.Bond E → ℝ} {f : Flow (Leaf.Bond E)}

theorem center_empty (hj : ∀ i, J (Leaf.c i) = 0)
    (hf : atom (Leaf.src u v) (Leaf.dst V) J 0 f ≠ 0) (i : Side E) (p : Bool) :
    f (Leaf.c i,p) = 0 := by
  rw [Merge.atom_eq] at hf
  have hw := left_ne_zero_of_mul hf
  by_contra hp
  apply hw
  refine prod_eq_zero (mem_univ (Leaf.c i,p)) ?_
  simp only [XY.Current.rate,hj,zero_div,zero_pow hp]

theorem net_zero (hj : ∀ i, J (Leaf.c i) = 0)
    (hf : atom (Leaf.src u v) (Leaf.dst V) J 0 f ≠ 0) : Arrow.net f = 0 := by
  have hc (i : Side E) : Arrow.net f (Leaf.c i) = 0 := by
    simp only [Arrow.net,center_empty hj hf,Nat.cast_zero,sub_zero]
  have hk (i : Side E) : Arrow.net f (Leaf.k i) = 0 := by
    have he := (Leaf.link u v i).abs_net (Leaf.off u v) hf
    rw [hc,Int.natAbs_zero] at he
    exact Int.natAbs_eq_zero.mp he
  funext a
  rcases a with ⟨i,_ | _⟩
  · exact hc i
  exact hk i

theorem atom_initial (u v : E → V) (hj : ∀ i, J (Leaf.c i) = 0)
    (t : Leaf.Bond E → ℝ) (f : Flow (Leaf.Bond E)) :
    atom (Leaf.src u v) (Leaf.dst V) J t f = atom (Leaf.src u v) (Leaf.dst V) J 0 f := by
  have he : atom (Leaf.src u v) (Leaf.dst V) J t f =
      atom (Leaf.src u v) (Leaf.dst V) J 0 f * Real.exp (Merge.shift t (Arrow.net f)) := by
    simp only [Merge.atom_eq,Merge.tilt,Merge.shift_zero,Real.exp_zero]
    split <;> simp
  rw [he]
  by_cases hz : atom (Leaf.src u v) (Leaf.dst V) J 0 f = 0
  · rw [hz,zero_mul]
  simp [net_zero hj hz, Merge.shift]

variable [Fintype V]

theorem initial {N : ℕ+} (G : Graph N V E) (a : E → ℝ) (z : Snapshot N V E) :
    G.gain a 0 z = 0 := by
  let J := Leaf.strength (G.amp z.1 true) 0 (G.T z.1 0 z.2 true)
  have hj (i) : J (Leaf.c i) = 0 := by simp [J,Leaf.strength_c]
  have hn (e) : 0 ≤ J e := by
    rcases e with ⟨i,_ | _⟩
    · exact (hj i).ge
    exact mul_nonneg (Flow.amp_nonneg G z.1 i) (norm_nonneg _)
  have hZ : Z (Leaf.src G.u G.v) (Leaf.dst V) J (Leaf.bias a) 1 =
      Z (Leaf.src G.u G.v) (Leaf.dst V) J 0 1 :=
    (Arrow.hasSum_atom _ _ _ _).unique ((Arrow.hasSum_atom _ _ _ _).congr_fun
      (atom_initial _ _ hj _))
  change Moderate.Exchange.tableGain (Leaf.src G.u G.v) (Leaf.dst V) J (Leaf.bias a) 1 = 0
  rw [Arrow.gain_eq _ _ hn,F,F,hZ,sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Slope
end
