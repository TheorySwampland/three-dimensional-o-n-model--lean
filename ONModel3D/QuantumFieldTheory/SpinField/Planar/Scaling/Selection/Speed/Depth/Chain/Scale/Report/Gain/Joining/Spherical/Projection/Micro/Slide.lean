module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Exponential
import Mathlib.Tactic.Ring

/-! Move the analytic exponential multiplier onto bounded tests. On a plain
graph the new test against the reserved point reads the required smaller copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s Δ : ℝ}

variable (hp : 0 ≤ F.protect) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l)
    (C : ℝ) (θ : Wide) (D : Spacing)

local notation "B" => (s/a.val)
local notation "W" => Local F u

def ratio (Δ : ℝ) (w : W) :=
  if Plain w.val then
    exp (Δ * height B w.val) * tariff F C θ.val (shrink s a w.val) /
      Slot.price (charge F D) θ.val w.val
  else 0

theorem measurable_ratio :
    Measurable (ratio (F := F) (u := u) (s := s) a C θ D Δ) := by
  refine Measurable.ite (measurable_plain F u) ?_ measurable_const
  exact ((((height_measurable B).comp measurable_subtypeVal).const_mul Δ).exp.mul
    ((measurable_tariff F C θ.val).comp ((measurable_shrink s a).comp
      measurable_subtypeVal))).div ((Slot.measurable_price (charge F D) θ.val).comp
        measurable_subtypeVal)

theorem slide {K : ℝ} (hC : 0 < C) (hD : D.val = headroom B Δ C K θ.val)
    (hk : ∀ (w : W) (hw : Plain w.val),
      Slot.size F (small hp w hs a ha ht hw).val ≤ Slot.size F w.val + w.val.1 * K) :
    ∃ Y : ℝ → Mass F u →L[ℝ] Mass F u, AnalyticAt ℝ Y Δ ∧ ∀ δ, |δ-Δ| < 1 →
      ∀ R : Table.Map W, ∃ P : Table.Map W,
        (∀ y, N.eval _ (Y δ y) R = N.eval _ y P) ∧
        ∀ w, P w = ratio (s := s) a C θ D Δ w * exp ((δ-Δ)*height B w.val) *
          R (restrictPlain hp hs a ha ht w) := by
  have hb : 1 ≤ B := (one_le_div a.property).mpr ha
  refine exponential (measurable_restrictPlain hp hs a ha ht)
    (measurable_ratio (s := s) a C θ D)
    ((height_measurable B).comp measurable_subtypeVal)
    (fun w => mul_nonneg (Nat.cast_nonneg _) (log_nonneg hb)) ?_ Δ
  intro w
  rw [ratio]
  split
  · rename_i hw
    exact paid θ.nonneg hC hD hw rfl (hk w hw)
  simp

theorem point_slide {δ : ℝ} {P R : Table.Map W} (w : W) (hw : Plain w.val)
    (h : P w = ratio (s := s) a C θ D Δ w * exp ((δ-Δ)*height B w.val) *
          R (restrictPlain hp hs a ha ht w)) :
    N.eval _ (point (F := charge F D) θ w) P =
      N.eval _ ((B^δ)^w.val.1 • copy C θ.val (small hp w hs a ha ht hw)) R := by
  have hb := div_pos (a.property.trans_le ha) a.property
  change Slot.price (charge F D) θ.val w.val * P w =
    (B^δ)^w.val.1 * (tariff F C θ.val (shrink s a w.val) * R (small hp w hs a ha ht hw))
  rw [h,ratio,ite_eq_left hw,restrictPlain,dite_eq_left hw]
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne',
    mul_right_comm (exp _),← exp_add,← add_mul,show Δ+(δ-Δ)=δ by ring,
    height_exp hb,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
