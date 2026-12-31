module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Fixed
import Mathlib.Tactic.NormNum

/-! At the reference law, reading the first period's local column
through the exterior of the second returns the same energy-three
vector in the second exterior coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Critical.Interaction (Kernel)
open Mobius.Table (Kit)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
set_option maxHeartbeats 1400000
open Slot (Room Placement Mass)
open Speed.Depth.Radial.Magnetic.Word (period_power)

variable {κ κ' ι : Type} [Fintype κ] [Fintype κ'] {F : Frame κ} {H : Frame κ'}
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N N₀ : Tuning κ} {M : Tuning κ'} {K : Kernel 2} {Δ : ℝ}
    {k : Kit κ} {m : Kit κ'} {r : ℕ} {q : ℝ} {u : Wide} {o : F.Tables}
local notation "E" => (Fin r → ℝ)

variable {f : (κ → ℝ) →L[ℝ] (Stress.Insertion.Radial.Space (magneticExtension K) Δ)} {g : (Stress.Insertion.Radial.Space (magneticExtension K) Δ) →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    {f' : (κ' → ℝ) →L[ℝ] (Stress.Insertion.Radial.Space (magneticExtension K) Δ)} {g' : (Stress.Insertion.Radial.Space (magneticExtension K) Δ) →L[ℝ] κ' → ℝ} {D' : (κ' → ℝ) →L[ℝ] κ' → ℝ}
    (a : Realization F N K Δ k f g D) (b : Realization H M K Δ m f' g' D')
    (hA : F.protect = H.protect) (hc : Control (Flow.radial K Δ F.ratio.val) f g D (F.ratio.val^3))
    {s : F.Solvable ι N₀ r o (Flow.reference K Δ k F.protect F.ratio.val)} (c : s.PeriodData)
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (L : (ι → ℝ) →L[ℝ] κ → ℝ)

include a hc in
theorem dual_base :
    dual s u (F.slice o u.width) = D := by
  change matrix (s.twin.sampled u (F.put o u.width (F.slice o u.width))) = D
  rw [F.put_slice,s.twin.sampled_base rfl s.steady]
  refine matrix_ext fun i j => ?_
  rw [entry_matrix,bounded_finite]
  exact a.dual hc.inverse s.steady s.pairing i j

include a b hc hA c in
theorem read_base (e : E →L[ℝ] (Stress.Insertion.Radial.Space (magneticExtension K) Δ)) (he : ∀ w, F.ratio.val^3 • Flow.radial K Δ F.ratio.val (e w) = e w)
    (hl : L.comp c.column = g.comp e) :
    (exterior H h o (F.slice o u.width)).comp
      (localColumn s h p L (F.slice o u.width)) = g'.comp e := by
  let z := F.slice o u.width
  let A := exterior H h o z
  let J := D.comp (g.comp e)
  have hh : |(1/2:ℝ)| * ‖(1 : E →L[ℝ] E)‖ < 1 := by
    have hn : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact (mul_le_mul_of_nonneg_left hn
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt (by norm_num)
  have hz : lift s u L z = J := by
    unfold z
    rw [Change.lift,dual_base a hc,Chart.Equation.at_base,(c.formulas u).1]
    exact congrArg D.comp hl
  have hs := (ContinuousLinearMap.compL ℝ E (Mass F q) (κ' → ℝ) A).hasSum
    (h.armSum_powers ((p.column u).comp J) hh)
  rw [Change.localColumn,hz,period_power,c.period_zero,carry_zero]
  refine hs.unique ?_
  refine (mixed_sum hc (pow_nonneg F.ratio.property.le 3) g' e he).congr_fun fun n => ?_
  rw [one_pow]
  change (A.comp ((h.advance n).comp (p.column u))).comp J = _
  unfold A z
  rw [bridge a b hA s.steady h p n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
