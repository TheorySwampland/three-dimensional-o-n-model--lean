module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Renewal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Derivative
import Mathlib.Tactic.Ring

/-! Only the final exponential factor depends on the output width. The
response, its integer powers and the correction use unchanged layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Network Filter Meet Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Wide)
open scoped Topology

variable {ι κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Flow.Frame κ}
    {α u η γ : Wide} {l : Filter ℕ} {w : ℕ → ℝ}

theorem derivative_width (p : Family ℕ X (Table.Map F.Tone))
    (hu : u.val ≤ η.val) (hη : η.val ≤ γ.val) :
    Close l w (derivative (Move.read (F.widen u.val γ.val) p))
      (fixed X (F.widen η.val γ.val) ⋄ derivative (Move.read (F.widen u.val η.val) p)) := by
  refine Close.of_diag fun s n x => ?_
  rw [fixed_row,differentiate_read,differentiate_read]
  apply ContinuousLinearMap.ext
  intro y
  exact (DFunLike.congr_fun (Table.relax_comp F.size F.size_nonneg F.measurable_tone
    hu hη) (derivative p s n (fun _ => x) y)).symm

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) {δ θ : ℝ}

theorem flow_width (hu : u.val < η.val) (hη : η.val ≤ γ.val) (x : Table.Map F.Tone) :
    (F.widen η.val γ.val).comp (B.flow u.val η.val x) = B.flow u.val γ.val x := by
  ext y t
  rw [ContinuousLinearMap.comp_apply,B.flow_eq u hu,B.flow_eq u (hu.trans_le hη),
    Flow.Frame.widen,Table.relax_apply_of_le _ _ _ hη,F.emit_apply,F.emit_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : F.damp u.val γ.val t =
      Real.exp (-(γ.val-η.val)*F.size t) * F.damp u.val η.val t := by
    rw [Flow.Frame.damp,Flow.Frame.damp,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [he]
  ring

set_option maxHeartbeats 1000000 in
theorem moving_width (hδ : Time.Margin F δ) (ha : α.val + δ * Tree.scope F < u.val)
    (hu : u.val < η.val) (hη : η.val ≤ γ.val) (x : Table.Map F.Tone) :
    (F.widen η.val γ.val).comp (Time.moving B hδ ha θ η x) =
      Time.moving B hδ ha θ γ x := by
  have he (y : Table.Map F.Tone) :
      F.widen η.val γ.val (F.widen u.val η.val y) = F.widen u.val γ.val y :=
    DFunLike.congr_fun (Table.relax_comp F.size F.size_nonneg F.measurable_tone hu.le hη) y
  have hf := flow_width B hu hη (F.widen α.val u.val x)
  apply ContinuousLinearMap.ext
  intro y
  simp only [Time.moving,total_field,ContinuousLinearMap.comp_apply,_root_.add_apply,map_add,he]
  exact congrArg (· + _) (DFunLike.congr_fun hf y)

variable {q : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (X →L[ℝ] (Fin r → ℝ))}
    {a t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

set_option maxHeartbeats 1500000 in
theorem moving_close (hδ : Time.Margin F δ) (ha : α.val + δ * Tree.scope F < u.val)
    (hu : u.val < η.val) (hη : η.val ≤ γ.val)
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o α.width)))
    (hR : BoundedCoeff l R)
    (h₁ : HasFPowerSeriesAt (Time.moving B hδ ha θ η) a (F.slice o α.width))
    (h₂ : HasFPowerSeriesAt (Time.moving B hδ ha θ γ) t (F.slice o α.width)) :
    Close l w (fixed X (F.widen η.val γ.val) ⋄ atTable a (F.slice o α.width) q ⋄ R)
      (atTable t (F.slice o α.width) q ⋄ R) := by
  have h := (Evaluates.constant (F.widen η.val γ.val)).compose
    (Evaluates.field h₁ hq ho hw.zero) hw.zero
  have hc := h.close (Evaluates.field h₂ hq ho hw.zero) hq ho hw
    (.of_forall (moving_width B hδ ha hu hη))
  exact (chain_assoc _ _ _).symm.trans (hc.left _ hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
