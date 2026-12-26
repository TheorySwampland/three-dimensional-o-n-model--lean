module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Count
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Support
import Mathlib.Tactic

/-! Compact support controls the tilted count and all clipped readings,
including the discontinuous test and its product with the innovation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

variable {ν : Measure (World N V E m)}
  (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
  (h : Balance.Support (2*C) R ν) (hs : s ∈ Ito.slab b)

def signed (b C R s : ℝ) (rev : Bool) (j : Fin m) (i : Side E) (l : Fin 2)
    (ω : World N V E m) :=
  high G a b C R s rev i l (now ω (Balance.node rev j)) *
    Mesh.innovation rev j ω.2 (Flow.axis i l)

variable [IsFiniteMeasure ν]
include w h hs

theorem integrable_count (k : ℕ) (i : Side E) :
    Integrable (fun ω => count G a s i (now ω k)) ν :=
  h.integrable w.hR ((continuous_count G a (w.pos hs) i).comp
    (Convert.continuous_now m k)).continuousOn

theorem integrable_cost (hk : k ≤ m) (i : Side E) :
    Integrable (fun ω => Difference.cost G a b s (now ω k) i) ν := by
  obtain ⟨hq,hx⟩ := h.pushed hk
  exact (w.integrable_cost G a hs hq hx i).comp_measurable (Balance.continuous_snapshot k).measurable

theorem integrable_high (hk : k ≤ m) (rev : Bool) (i : Side E) (l : Fin 2) :
    Integrable (fun ω => high G a b C R s rev i l (now ω k)) ν := by
  refine (integrable_count w G a h hs k i).mono'
    (((measurable_high G a w hs rev i l).comp
      (Convert.continuous_now m k).measurable).aestronglyMeasurable) ?_
  filter_upwards [h.ae] with ω hw
  rw [Real.norm_eq_abs]
  exact high_le w G a hs (Balance.snapshot_mem hw hk) rev i l

theorem integrable_signed (rev : Bool) (j : Fin m) (i : Side E) (l : Fin 2) :
    Integrable (signed G a b C R s rev j i l) ν := by
  refine (integrable_high w G a h hs (Balance.node_le rev j) rev i l).mul_bdd
    (c := 2*R) (Balance.continuous_innovation rev j (Flow.axis i l)).aestronglyMeasurable ?_
  filter_upwards [h.path] with ω hw
  rw [Real.norm_eq_abs]
  exact (Clip.abs_innovation_le rev j ω.2 (Flow.axis i l)).trans
    (mul_le_mul_of_nonneg_left (hw _) two_pos.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
