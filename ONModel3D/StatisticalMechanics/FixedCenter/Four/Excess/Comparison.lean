module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Field
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Support
import Mathlib.Tactic

/-! A single real column affects just one positive radius. Replacing it
therefore costs the one-strand factor 256, regardless of the other counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem radii (G : Graph N V E) (s : ℝ) (i : Side E) (l : Fin 2)
    (hq : z.1 = z'.1) (ho : ∀ d, d ≠ Flow.axis i l → z.2 d = z'.2 d) :
    G.T z.1 s z.2 true = Function.update (G.T z'.1 s z'.2 true) i (G.T z.1 s z.2 true i) := by
  funext k
  by_cases hk : k = i
  · rw [hk,Function.update_self]
  have he (r : Fin 2) : ((k,true),r) ≠ Flow.axis i l := by simp [Flow.axis,hk]
  rw [Function.update_of_ne hk]
  simp only [Graph.T, Graph.Z,point,hq,ho _ (he _)]

theorem count_compare (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
    (hs : s ∈ Ito.slab b) (i : Side E) (l : Fin 2)
    (hz : z ∈ Balance.region N V E (2*C) R)
    (hz' : z' ∈ Balance.region N V E (2*C) R) (hq : z.1 = z'.1)
    (ho : ∀ d, d ≠ Flow.axis i l → z.2 d = z'.2 d) :
    count G a s i z ≤ 256 * count G a s i z' := by
  have hv := w.box G hs hz'.1 hz'.2
  have hu := Leaf.K_compare G.u G.v (Flow.amp_nonneg G z'.1) a (w.pos hs)
    (Difference.pos_of_box G hv) (hv i) (w.box G hs hz.1 hz.2 i)
  rw [count_eq w G a hs hz,count_eq w G a hs hz',radii G s i l hq ho,
    show G.amp z.1 true = G.amp z'.1 true by rw [hq],mul_left_comm (256:ℝ)]
  exact mul_le_mul_of_nonneg_left hu two_pos.le

theorem test (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
    (θ : ℝ) (hs : s ∈ Ito.slab b) (rev : Bool) (j : Fin m) (i : Side E) (l : Fin 2) :
    Label.Test rev j (Flow.axis i l) C R 256
      (fun ω => count G a s i (now (Rotation.world G θ ω) (Balance.node rev j)))
      (fun z => high G a b C R s rev i l (Rotation.snapshot G θ z)) := by
  have hk := Balance.node_le rev j
  refine ⟨(continuous_count G a (w.pos hs) i).measurable.comp
    ((Convert.continuous_now _ _).measurable.comp (continuous_world G θ m).measurable),
    (measurable_high G a w hs rev i l).comp (continuous_snapshot G θ).measurable,?_,?_⟩
  · intro ω hw
    exact high_le w G a hs (in_region G θ hw hk) rev i l
  intro ω hw ω' hw' hq ho
  refine count_compare w G a hs i l (in_region G θ hw hk) (in_region G θ hw' hk)
    (congrArg (Rotation.turn G θ) hq) ?_
  intro d hd
  change Mesh.X ω.2 (Balance.node rev j) d = Mesh.X ω'.2 (Balance.node rev j) d
  rw [← Clip.X_column,← Clip.X_column ω'.2,ho d hd]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
