module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Bound

/-! The instantaneous central count is bounded by the terminal mean and
the radius divided by time, including the case of a zero radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

variable [DecidableEq V] [DecidableEq E]

theorem count_nonneg (hs : 0 < s) (x : Snapshot N V E) : 0 ≤ count G t i s x :=
  Leaf.K_nonneg G.u G.v (fun _ => norm_nonneg _) t hs (fun _ => norm_nonneg _) i

theorem innerCount_nonneg (hs : 0 < s) (x : Snapshot N V E) : 0 ≤ innerCount G t i s x :=
  Leaf.C_nonneg G.u G.v (fun _ => norm_nonneg _) t hs (fun _ => norm_nonneg _) i

theorem central_le (hs : 0 < s) (x : Snapshot N V E) :
    innerCount G t i s x ≤ count G t i s x + G.T x.1 s x.2 true i / s := by
  let T := G.T x.1 s x.2 true
  let α := G.amp x.1 true
  have hT : 0 ≤ T := fun _ => norm_nonneg _
  have hα : 0 ≤ α := fun _ => norm_nonneg _
  change Leaf.C G.u G.v α t s T i ≤ Leaf.K G.u G.v α t s T i + T i / s
  rcases (show 0 ≤ T i from hT i).eq_or_lt with hz | hp
  · have he := Leaf.central_le G.u G.v hα t hs hT
      (show α i * T i ≤ T i / s by rw [← hz, mul_zero, zero_div])
    have hf := he.trans (Leaf.terminal_le_K G.u G.v hα t hs hT i)
    unfold Leaf.central at hf
    linarith only [hf, Leaf.C_zero_le G.u G.v hα hs hT i]
  · exact mean_compare _ _ (Leaf.strength_nonneg hα hs hT) (Leaf.bias t)
      (Leaf.link G.u G.v i) (Leaf.off G.u G.v) (div_pos hp hs)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
