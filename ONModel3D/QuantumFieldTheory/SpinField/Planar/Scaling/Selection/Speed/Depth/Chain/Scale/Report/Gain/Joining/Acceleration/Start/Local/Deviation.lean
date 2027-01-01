module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Defect

/-! The local vacuum response has the same period defect as the
mass-valued column. Bound both at once on a common neighborhood,
uniformly in the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Flow.Slot (Mass)
open Filter
open scoped Topology

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {θ : Wide} {R : ℕ} {o : F.Tables} {V : Flow.Family → ℝ} {P : Tuning κ}
    (s : F.Solvable τ P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (τ → ℝ) →L[ℝ] κ → ℝ)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def vacuumCorrection (x : Table.Map F.Tone) : (Fin R → ℝ) →L[ℝ] ℝ :=
  (Slot.pairing h.fit.one h.upper θ Flow.vacant o x).comp (columnCorrection s h p S x)

theorem vacuumCorrection_analytic (d : s.PeriodData) :
    AnalyticAt ℝ (vacuumCorrection s h p S) (F.slice o θ.width) :=
  Chart.analytic_comp (Slot.pairing_analytic h.fit.one h.upper θ Flow.vacant o _)
    (columnCorrection_analytic s h p S d)

theorem vacuum_split (d : s.PeriodData) :
    ∀ᶠ x in 𝓝 (F.slice o θ.width), ∀ v : Fin R → ℝ,
      Slot.pairing h.fit.one h.upper θ Flow.vacant o x (Joint.Change.localColumn s h p S x v) =
        (weights h p o x (Joint.Change.lift s θ S x v)).2 +
        vacuumCorrection s h p S x (Joint.Change.power s θ x v - v) := by
  filter_upwards [column_split s h p S d] with x hx v
  rw [hx v,map_add]
  rfl

theorem period_bound (d : s.PeriodData) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (F.slice o θ.width), ∀ v : Fin R → ℝ,
      let a := Joint.Change.lift s θ S x v
      let e := Joint.Change.power s θ x v - v
      ‖Joint.Change.localColumn s h p S x v - unitArms h (p.column θ a)‖ +
        ‖Slot.pairing h.fit.one h.upper θ Flow.vacant o x (Joint.Change.localColumn s h p S x v) -
          (weights h p o x a).2‖ ≤ C * ‖e‖ := by
  let b := F.slice o θ.width
  let f := fun x => ‖columnCorrection s h p S x‖ + ‖vacuumCorrection s h p S x‖
  have hf : ContinuousAt f b :=
    (columnCorrection_analytic s h p S d).continuousAt.norm.add
      (vacuumCorrection_analytic s h p S d).continuousAt.norm
  have h₀ : 0 ≤ f b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨f b + 1,add_pos_of_nonneg_of_pos h₀ one_pos,?_⟩
  filter_upwards [column_split s h p S d,vacuum_split s h p S d,
    hf.eventually (gt_mem_nhds (lt_add_one (f b)))] with x hx hy hz v
  intro a e
  rw [hy v,hx v]
  unfold a
  rw [add_sub_cancel_left,add_sub_cancel_left]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg e))
  change _ ≤ f x * ‖e‖
  unfold f
  rw [add_mul]
  exact add_le_add ((columnCorrection s h p S x).le_opNorm e)
    ((vacuumCorrection s h p S x).le_opNorm e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
