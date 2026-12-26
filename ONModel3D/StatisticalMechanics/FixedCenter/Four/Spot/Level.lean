module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Region
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Bond

/-! Each center radius is measured in units of its cutoff. Both inverse-radius factors then have the same form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

theorem value_atSide (p : Bool) (i : Side E) (q : Base N V E) (l : Bool) :
    value G (atSide G p i) q l =
      if p then G.A q.1 (corner G.u G.v i) l else q.2 (i.1,l) := by
  cases p <;> rfl

theorem radius (x : Snapshot N V E) (i : Side E) (p l : Bool) :
    Velocity.radius G p l x i = ‖value G (atSide G p i) x.1 l‖ := by
  cases p <;> rfl

theorem continuous_value (j : Site V E) (p : Bool) : Continuous fun q => value G j q p := by
  cases j with
  | inl i => exact (G.continuous_A i p).comp continuous_fst
  | inr e => exact (continuous_apply (e,p)).comp continuous_snd

theorem continuous_level (C : ℝ) (j : Site V E) : Continuous (level G C j) :=
  (continuous_value G j true).norm.div_const _

theorem scale_pos (hC : 1 ≤ C) (j : Site V E) : 0 < scale C j := by
  cases j
  · exact one_pos
  · exact zero_lt_one.trans_le hC

theorem level_nonneg (hC : 1 ≤ C) (j : Site V E) (q : Base N V E) :
    0 ≤ level G C j q := div_nonneg (norm_nonneg _) (scale_pos hC j).le

theorem level_le (hC : 1 ≤ C) (j : Site V E) (q : Base N V E) :
    level G C j q ≤ ‖value G j q true‖ := by
  apply div_le_self (norm_nonneg _)
  cases j
  · exact le_rfl
  · exact hC

theorem value_le {q : Base N V E} (hb : Flow.Bounded (2*C) q) (j : Site V E) (p : Bool) :
    ‖value G j q p‖ ≤ 2*scale C j := by
  cases j with
  | inl i =>
    change ‖G.A q.1 i p‖ ≤ 2 * 1
    cases p
    · exact (Trace.norm_coord_le G.axes.cd (q.1 i)).trans (by norm_num)
    · exact (Trace.norm_coord_le G.axes.ab (q.1 i)).trans (by norm_num)
  | inr e => exact hb (e,p)

theorem ratio_le {q : Base N V E} (hb : Flow.Bounded (2*C) q) (j : Site V E) :
    ‖value G j q false‖ / ‖value G j q true‖ ≤ 2 / level G C j q := by
  rw [level,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (value_le G hb j false) (norm_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
