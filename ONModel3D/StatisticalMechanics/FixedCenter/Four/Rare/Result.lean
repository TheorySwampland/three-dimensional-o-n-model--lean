module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Sum
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Scale
import Mathlib.Tactic

/-! Uniform single-edge rejection estimate under the tilted old law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

variable [Fintype V] [Fintype E] {G : Graph N V E} {t : E → ℝ}

theorem integrable_reject [DecidableEq E] (h : Resample.Valid G t m Δ C R) (K : ℝ) (e : E) :
    Integrable (Resample.reject G t Δ C K R e) (Tilted.law G t m Δ) := by
  have := h.tilted
  refine Integrable.of_bound (Resample.measurable_reject G t C K R m Δ e).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  have hu := Resample.reject_le G t C K R h.size e ω
  rw [Real.norm_of_nonneg hu.1]
  exact hu.2

theorem bound [DecidableEq E]
    (h : Resample.Valid G t m Δ C (C * Real.sqrt b))
    (hr : Radial.Control G t m Δ e) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : (m:ℝ)*Δ ≤ b) (hs : b ≤ Buffer.threshold G.β) :
    (∫ ω, Resample.reject G t Δ C (C^2) (C * Real.sqrt b) e ω ∂Tilted.law G t m Δ) ≤
      constant G.β * Real.exp (-(decay G.β) * C^2) := by
  have hC := zero_le_one.trans h.center
  obtain ⟨hi,hu⟩ := alarm_le hr hb hb' hm hs hC
  obtain ⟨hj,hv⟩ := counts_le hr (hm.trans hs) C
  have he := integral_mono (integrable_reject h (C^2) e) (hi.fun_add hj)
    (reject_le G t h.size hC h.radius (C^2) e)
  rw [integral_add hi hj] at he
  exact he.trans ((add_le_add hu hv).trans_eq (by rw [constant,add_mul]))

theorem bound_pow [DecidableEq E] {v : ℝ}
    (h : Resample.Valid G t m Δ C (C * Real.sqrt b))
    (hr : Radial.Control G t m Δ e) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : (m:ℝ)*Δ ≤ b) (hs : b ≤ Buffer.threshold G.β)
    (hv : 0 < v) (hd : D G.β ≤ d) (hC : C = d * Real.sqrt (Real.log (2/v)))
    (hc : constant G.β ≤ Real.log (2/v)) :
    (∫ ω, Resample.reject G t Δ C (C^2) (C * Real.sqrt b) e ω ∂Tilted.law G t m Δ) ≤ v^60 := by
  refine (bound h hr hb hb' hm hs).trans ?_
  rw [hC]
  exact pow_le G.pos hd hv hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
