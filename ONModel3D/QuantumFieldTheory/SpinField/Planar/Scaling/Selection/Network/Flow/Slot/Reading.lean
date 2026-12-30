module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Analytic.Constructions

/-! Pair the local graph measure with a fixed exterior family. The empty diagram contributes a constant. Every other coefficient is read as a bounded coordinate of the magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period.Magnetic (N)
open MeasureTheory

variable {κ : Type} {F : Frame κ} {u : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (v : Family)

include hA hu in
theorem pair_bound (x : Local F u) :
    |(price F η.val x.val)⁻¹| * load F.ratio.val F.cost η.val (join v x.val) ≤ allowance F η v := by
  have hp := price_pos F η.val x.val
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm (price F η.val x.val)]
  exact joined_load hA hu x.property η v

/-- A single external reading on every atom of the local space. -/
def readSite (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (v : Family) :
    Site F.ratio.val F.cost (allowance F η v) (Local F u) where
  width _ := η.width
  family x := join v x.val
  factor x := (price F η.val x.val)⁻¹
  width_measurable := measurable_const
  family_measurable := measurable_join.comp (measurable_const.prodMk measurable_subtypeVal)
  factor_measurable := ((measurable_price _ _).comp measurable_subtypeVal).inv
  nonneg := (allowance_pos _ _ _).le
  positive _ := η.nonneg
  pays := pair_bound hA hu η v

variable (o : F.Tables)

/-- The affine functional of a magnetic table at fixed width. -/
def readAt (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (v : Family) (o : F.Tables)
    (x : Table.Map F.Tone) : Table.Map (Local F u) :=
  (readSite hA hu η v).read F.ratio.property F.cost_pos F.period_pos (F.put o η.width x)

theorem readAt_analytic (x : Table.Map F.Tone) :
    AnalyticAt ℝ (readAt hA hu η v o) x := by
  exact ((readSite hA hu η v).read_analytic F.ratio.property F.cost_pos F.period_pos _).comp
    (put_analytic o η x)

def pairing (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (v : Family) (o : F.Tables)
    (x : Table.Map F.Tone) : Mass F u →L[ℝ] ℝ :=
  (N.eval (Local F u)).flip (readAt hA hu η v o x)

theorem pairing_analytic (x : Table.Map F.Tone) :
    AnalyticAt ℝ (pairing hA hu η v o) x := by
  have h := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Table.Map (Local F u))
    (F := Mass F u →L[ℝ] ℝ) (N.eval (Local F u)).flip (readAt hA hu η v o x)
  exact h.comp (readAt_analytic hA hu η v o x)

theorem pairing_point (x : Table.Map F.Tone) (w : Local F u) :
    pairing hA hu η v o x (point η w) =
      value F.cost F.period_pos (F.put o η.width x) η.width (join v w.val) := by
  change N.eval (Local F u) (point η w) (readAt hA hu η v o x) = _
  rw [point,map_smul,_root_.smul_apply,N.eval_dirac,readAt,Site.read_apply]
  change price F η.val w.val * ((price F η.val w.val)⁻¹ * _) = _
  exact mul_inv_cancel_left₀ (price_pos _ _ _).ne' _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
