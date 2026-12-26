module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Tail

/-! The annular comparison on the actual rotated record holds uniformly in the time mesh, volume, and angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

open Integrate (Mark Pair)

variable [Fintype V] [Fintype E] {G} {t : E → ℝ} {B : ℝ}
variable (hd : Fill.Degree G) (hv : Resample.Valid G t m Δ C (C * Real.sqrt b))
  (w : Difference.Window b (2*C) (C * Real.sqrt b)) (hm : (m:ℝ)*Δ ≤ b)
  (hsmall : b*C^8 ≤ 1/256) (hs : s ∈ Ito.slab b) (θ : ℝ) (k : Fin m)

include hd hv w hm hsmall hs

theorem compare (u : E → ℝ) (B : ℝ)
    (hi : Integrable (fun x => ∑ i, Count.tail G u s (B/48) x i)
      (Orbit.scene G θ (Resample.law G t m Δ C (C^2) (C * Real.sqrt b)) k)) :
    Compares G u s B C (constant N G.β)
      (Orbit.scene G θ (Resample.law G t m Δ C (C^2) (C * Real.sqrt b)) k) := by
  intro j
  have hi' := Passage.integrable_relaxed G u hd (w.pos hs) hi j
  have := hv.probability (C^2)
  have ho := Orbit.scene_probability G θ (Resample.law G t m Δ C (C^2) (C * Real.sqrt b)) k
  rw [frame_eq] at ho hi' ⊢
  let r := fun x : Snapshot N V E => level G C j x.1
  have hr : Measurable r := (continuous_level G C j).measurable.comp measurable_fst
  have hp := (price_pos N G.β).le
  have hc : 0 ≤ 8 * Choose.cost G.β := mul_nonneg (by norm_num) (Choose.cost_pos _).le
  constructor
  · exact Bands.compare hv (measurable_frame G θ k) hr measurable_const measurable_const
      (fun _ => zero_le_one) (fun _ => zero_le_one) (integrable_const _) hp hc
      (shift hd hv w hm hsmall hs θ k (fun _ => zero_le_one) (matched_one G C s j))
  · exact Bands.compare hv (measurable_frame G θ k) hr
      (Stretch.measurable_tail G u s B j) (Stretch.measurable_tail G u s (B/4) j)
      (Stretch.nonneg_tail G u (w.pos hs) B j) (Stretch.nonneg_tail G u (w.pos hs) (B/4) j)
      hi' hp hc (shift hd hv w hm hsmall hs θ k (Stretch.nonneg_tail G u (w.pos hs) B j)
        (matched_tail G u C (w.pos hs) B j))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
