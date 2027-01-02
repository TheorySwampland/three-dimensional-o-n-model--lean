module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Climb
import Mathlib.Tactic.Ring

/-! The two paid pairs give the same scalar at every width. The long-step hypothesis on the solution gives the strict margin at the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open PowerSeries (C)
open scoped Classical Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables}

def ratio (o : F.Tables) (u : Wide) (z : Table.Map F.Tone) :=
  Read.scalar o u (F.gaugePair F.long 0) z / Read.scalar o u (F.gaugePair F.long 1) z

theorem actual_pair (hc : ∀ i : Fin 2, F.fee (F.gaugePair F.long i) ≤ F.bound) (o : F.Tables) (Y : Flow.Family → ℝ) (i : Fin 2) :
    Flow.bounded ((F.couples o F.long).form Y) i = Y (F.gaugePair F.long i) := by
  rw [Flow.bounded_finite]
  exact (F.scale_read o (F.gaugePair F.long) .of_discrete (fun _ => 1) measurable_const
    Y i (by rw [abs_one,one_mul]; exact hc i)).trans (one_mul _)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V) (u : Wide)

local notation "c₀" => F.slice o u.width

variable (hc : ∀ i : Fin 2, F.fee (F.gaugePair F.long i) ≤ F.bound)

include hc in
theorem actual_quotient (Y : Flow.Family → ℝ) :
    Flow.bounded ((F.gauge H.steady F.long H.long).form Y) () = Y (F.gaugePair F.long 0) / Y (F.gaugePair F.long 1) := by
  rw [Flow.bounded_finite,Flow.Frame.gauge]
  erw [Flow.Symbol.through_form]
  exact congrArg₂ (· / ·) (actual_pair hc o Y 0) (actual_pair hc o Y 1)

include H hc in
theorem denominator : V (F.gaugePair F.long 1) ≠ 0 := by
  rw [← actual_pair hc o V 1]
  exact H.long

include H in
theorem ratio_base : ratio o u c₀ = V (F.gaugePair F.long 0) / V (F.gaugePair F.long 1) := by
  rw [ratio,Read.scalar,Read.scalar,F.put_slice,H.steady u]

include H hc in
theorem ratio_small : F.ratio.val⁻¹ * ‖ratio o u c₀‖ < 1 := by
  rw [ratio_base H u,← actual_quotient H hc V]
  have h := H.long'
  rw [abs_of_pos (F.finer F.long).property] at h
  exact h

include H hc in
theorem ratio_analytic : AnalyticAt ℝ (ratio o u) c₀ := by
  have h : Read.scalar o u (F.gaugePair F.long 1) c₀ ≠ 0 := by
    rw [Read.scalar,F.put_slice,H.steady u]
    exact denominator H hc
  exact (Reconcile.Projection.word_analytic o u (F.gaugePair F.long 0) c₀).div
    (Reconcile.Projection.word_analytic o u (F.gaugePair F.long 1) c₀) h

local notation "Y" => fun z => Flow.value F.cost F.period_pos (F.put o u.width z) u.width

include hc in
theorem climbing : ∀ᶠ z in 𝓝 c₀, ∀ j, H.climb.form (Y z) j =
    F.ratio.val⁻¹^j * (ratio o u z)^(j+1) := by
  have h : ∀ᶠ z in 𝓝 c₀, |F.ratio.val⁻¹| * ‖ratio o u z‖ < 1 := by
    rw [abs_of_pos (inv_pos.mpr F.ratio.property)]
    exact (continuousAt_const.mul (ratio_analytic H u hc).continuousAt.norm).eventually
      (gt_mem_nhds (ratio_small H u hc))
  filter_upwards [h] with z hz j
  change Flow.powers F.ratio.val⁻¹
    (Flow.bounded ((F.gauge H.steady F.long H.long).form (Y z)) ()) j = _
  rw [actual_quotient H hc]
  exact Flow.powers_apply hz j

include hc in
theorem geometric_column :
    ∀ᶠ z in 𝓝 c₀, ∀ j, column u (F.geometric H.climb rfl) z ((),j) =
      (F.ratio.val⁻¹ * ratio o u z)^j := by
  filter_upwards [column_formula u (F.geometric H.climb rfl) rfl,
    climbing H u hc] with z he h j
  rw [he]
  erw [Flow.Frame.geometric_form H.climb rfl]
  cases j with
  | zero => rw [ite_eq_left rfl,ite_eq_left rfl,mul_zero,add_zero,pow_zero]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_right (Nat.succ_ne_zero _),
      zero_add,Nat.add_sub_cancel,h,mul_pow,pow_succ F.ratio.val⁻¹]
    ring

theorem next_column :
    ∀ᶠ z in 𝓝 c₀, ∀ j, F.ratio.val * column u (F.geometric H.climb rfl) z ((),j+1) =
      column u H.climb z ((),j) := by
  filter_upwards [column_formula u (F.geometric H.climb rfl) rfl,
    column_formula u H.climb rfl] with z he h j
  rw [he,h]
  erw [Flow.Frame.geometric_form H.climb rfl,ite_eq_right (Nat.succ_ne_zero _),
    ite_eq_right (Nat.succ_ne_zero _),zero_add,Nat.add_sub_cancel,
    mul_left_comm,mul_inv_cancel₀ F.ratio.property.ne',mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
