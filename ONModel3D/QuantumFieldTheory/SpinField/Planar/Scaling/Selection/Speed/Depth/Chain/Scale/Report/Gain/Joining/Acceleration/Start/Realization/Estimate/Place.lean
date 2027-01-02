module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Insert
import Mathlib.Tactic.Ring

/-! Control every coordinate of the velocity insertion by a single chart price, leaving the size of its enclosing family visible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Network Network.Flow
open Letter.Period
open Letter.Period.Magnetic.Germ (sample sample_linear)
open Network.Flow.Joint.Density (read sheet chart scalar Reading)
open scoped Classical Topology

variable {κ P J : Type} [MeasurableSpace P] [CommRing J] [Algebra ℝ J]
    {F G : Frame κ} {o : F.Tables} {d : ℕ}
    (D : Fin d → MvPowerSeries (Fin d) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (z : Fin d → J)
    (t : Grade.Gain F o) (η : Wide) {x : (Fin d → ℝ) → Table.Map F.Tone}
    (hx : AnalyticAt ℝ x 0) (hb : x 0 = F.slice t.sheet η.width)
    (hr : G.ratio.val = F.ratio.val) (hc : t.a*F.cost ≤ G.cost)

set_option maxHeartbeats 1400000

open Finset
open Joint.Density (atPlace)
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {T : Tuning κ} {W : Flow.Family → ℝ}
    (hf : Fit F) (S : F.Solvable ι T d o W)
local notation "H" => atPlace η (t.down ∘ x) D M π z S.density

include hx hb hr hc hf

theorem place_bound (μ : Module.Dual ℝ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Flow.Family) (q : Flow.Sphere),
      Legal F.protect F.ratio.val w.2 →
      Transfer.amount t.a w * |μ (H (w,q))| ≤ C * G.cost^w.1 *
        markPrice G.ratio.val^(count w.2) * Real.exp (η.val * expense F.ratio.val (pad w q).2) := by
  choose C hC h using fun i => lifted D M t η hx hb (t.density S)
    (Joint.Density.test (R := Separated.Quotient D M) π (z i) μ)
  have h₀ := F.cost_pos
  refine ⟨(∑ i, C i) * F.cost,mul_nonneg (sum_nonneg fun i _ => hC i) h₀.le,
    fun w q hw => ?_⟩
  let b := Real.exp (η.val * expense F.ratio.val (pad w q).2)
  have hb' : 0 < b := Real.exp_pos _
  have ht : 0 < Transfer.amount t.a w := pow_pos (one_pos.trans_le t.one) _
  have h₁ : t.a^Grade.total w * |μ (H (w,q))| ≤ (∑ i, C i) * (F.diagram.amp (pad w q) * b) := by
    rw [atPlace,Joint.Density.row,map_sum,sum_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..)
      (pow_pos (one_pos.trans_le t.one) _).le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hh := h i (w,q,i)
    simp only [Grade.Gain.atPlace,Grade.amount_eq hf.one (Grade.Gain.large F) hw] at hh
    exact hh
  have hC' : 0 ≤ ∑ i, C i := sum_nonneg fun i _ => hC i
  apply le_of_mul_le_mul_left _ (pow_pos (one_pos.trans_le t.one) (Grade.total w))
  calc
    _ = Transfer.amount t.a w * (t.a^Grade.total w * |μ (H (w,q))|) := mul_left_comm _ _ _
    _ ≤ Transfer.amount t.a w * ((∑ i, C i) * (F.diagram.amp (pad w q) * b)) :=
      mul_le_mul_of_nonneg_left h₁ ht.le
    _ = (∑ i, C i) * b * (Transfer.amount t.a w * F.diagram.amp (pad w q)) := by ring
    _ ≤ (∑ i, C i) * b * (t.a^Grade.total w * F.cost * G.diagram.amp w) :=
      mul_le_mul_of_nonneg_left (extended t hr hc w q) (mul_nonneg hC' hb'.le)
    _ = _ := by
      change _ * (t.a^Grade.total w * F.cost *
        (G.cost^w.1 * markPrice G.ratio.val^(count w.2))) = _
      unfold b
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
