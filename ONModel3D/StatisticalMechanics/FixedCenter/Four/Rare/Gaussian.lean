module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Definition
import Mathlib.Tactic

/-! The two events that depend only on the old Gaussian sample have the
same Gaussian decay, uniformly in the length of the mesh. -/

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

theorem center_le (hr : Radial.Control G t m Δ e) (hs : (m:ℝ)*Δ ≤ Buffer.threshold G.β)
    (hC : 0 ≤ C) (p : Bool) :
    Integrable (center C e p) (Tilted.law G t m Δ) ∧
      (∫ ω, center C e p ω ∂Tilted.law G t m Δ) ≤
        2 * Real.sqrt (Buffer.constant G.β) * Real.exp (-(decay G.β) * C^2) := by
  have := Tilted.probability G hr.ht hr.size hr.short
  have hm : MeasurableSet {ω : World N V E m | C/2 ≤ ‖ω.1.2 (e,p)‖} :=
    measurableSet_le measurable_const (by fun_prop)
  refine ⟨(integrable_const _).indicator hm,?_⟩
  erw [center,integral_indicator_one hm]
  refine (Fluctuation.center_tail hr hs (div_nonneg hC zero_le_two) p).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold decay
  linarith only [mul_nonneg (Outside.decay_pos G.pos).le (sq_nonneg C)]

theorem path_le (i : Index E) (hr : Radial.Control G t m Δ i.1.1.1)
    (hb : 0 < b) (hb' : b ≤ 1) (hm : (m:ℝ)*Δ ≤ b)
    (hs : b ≤ Buffer.threshold G.β) (hC : 0 ≤ C) :
    Integrable (path (C * Real.sqrt b) i) (Tilted.law G t m Δ) ∧
      (∫ ω, path (C * Real.sqrt b) i ω ∂Tilted.law G t m Δ) ≤
        4 * Real.sqrt (Buffer.constant G.β) * Real.exp (-(decay G.β) * C^2) := by
  have := Tilted.probability G hr.ht hr.size hr.short
  have hh : MeasurableSet {ω : World N V E m | C * Real.sqrt b / 2 ≤ Mesh.maximum ω.2 i} :=
    measurableSet_le measurable_const ((Mesh.continuous_maximum i).measurable.comp measurable_snd)
  refine ⟨(integrable_const _).indicator hh,?_⟩
  erw [path,integral_indicator_one hh]
  have ht := Fluctuation.maximum_tail i hr hb hb' hm hs (div_nonneg hC zero_le_two)
  rw [div_mul_eq_mul_div] at ht
  refine ht.trans_eq ?_
  unfold decay
  ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
