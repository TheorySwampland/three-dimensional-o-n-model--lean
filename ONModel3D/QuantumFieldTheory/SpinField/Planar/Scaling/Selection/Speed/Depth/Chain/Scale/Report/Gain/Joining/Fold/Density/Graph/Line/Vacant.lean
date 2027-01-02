module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Vacant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula
import Mathlib.Tactic.Ring

/-! The empty-end kernel keeps its absolute time and the genuine vacuum subtraction. The flat radial factor leaves exactly the binary compensation of a tally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

open Shift (Row stamp)
open Meet.Resolvent (Sequence)
variable {o : F.Tables} {α : Wide} {J : ℕ → ℝ} {d : ℕ → X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open Network.Flow (Tuning Fit)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {N : Tuning κ} {out : Bool}


omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacant_paid (h : F.Paid N F.bound) (p : Fin F.ends.count × ℕ) :
    |(2:ℝ)^p.2| * F.fee (F.vacantChain p.1 p.2) ≤ F.bound := by
  have hh : |(2:ℝ)^p.2| ≤ |F.puff p.2| := by
    rw [Frame.puff,abs_mul,abs_of_pos (pow_pos F.ratio.property _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ F.ratio_ge)
  exact (mul_le_mul_of_nonneg_right hh (Flow.load_pos F.ratio.property F.cost_pos _ _).le).trans
    (h.vacuum p.1 p.2)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacant_form (h : F.Paid N F.bound) (o : F.Tables)
    (W : Flow.Family → ℝ) (p : Fin F.ends.count × ℕ) :
    (Exterior.vacant F o).form W p = (2:ℝ)^p.2 * W (F.vacantChain p.1 p.2) := by
  let g := fun q : Fin F.ends.count × ℕ => F.vacantChain q.1 q.2
  let m := fun q : Fin F.ends.count × ℕ => F.puff q.2
  have ht : Flow.Weight.trim (F.diagram.pull g .of_discrete) Flow.Weight.one m F.bound p =
      F.puff p.2 :=
    Flow.Weight.trim_one F.ratio.property F.cost_pos (σ := g) .of_discrete
      (u := m) (p := p) (h.vacuum p.1 p.2)
  change Flow.Weight.trim (F.diagram.pull g .of_discrete) Flow.Weight.one m F.bound p *
    W (F.vacantChain p.1 p.2) * (F.ratio.val^p.2)⁻¹ = _
  rw [ht,Frame.puff]
  have hv := mul_inv_cancel₀ (pow_ne_zero p.2 F.ratio.property.ne')
  calc
    _ = ((2:ℝ)^p.2 * W (F.vacantChain p.1 p.2)) *
        (F.ratio.val^p.2 * (F.ratio.val^p.2)⁻¹) := by ring
    _ = _ := by rw [hv,mul_one]

def vacant (o : F.Tables) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) : Trace X (Fin F.ends.count) :=
  fun s n x a i j => PowerSeries.C ((2:ℝ)^j) * Read.word o α R q s n x a (F.vacantChain i j)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Words.vacant (h : Words l w v o α R q) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o α.width)))
    (hf : Fit F) (hF : F.Paid N F.bound) (hp : 8 < F.period) :
    Record l w v q (fun z => Boundary.slice _ α
      ((Exterior.vacant F o).map (F.put o α.width z))) (Line.vacant o α R q) := by
  intro ρ σ hρ hσ
  refine Record.near (h.template (g := fun p => F.vacantChain p.1 p.2)
    (m := fun p => (2:ℝ)^p.2) hw (fun a _ _ => a) (delay_vacant hf hp)
    F.bound_nonneg (vacant_paid hF)) hw hq ho ?_ hρ hσ
  filter_upwards [(Flow.Slot.put_limit o α).eventually (Exterior.vacant F o).eval] with z hz
  refine Table.ext fun p => ?_
  have he := hz α p
  rw [show (Exterior.vacant F o).weight = Flow.Weight.one from rfl,
    Flow.Weight.one_level,mul_one,vacant_form hF] at he
  exact (fixed_apply o α _ _ z p).trans (he.symm.trans
    (Boundary.slice_apply α _ p).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
