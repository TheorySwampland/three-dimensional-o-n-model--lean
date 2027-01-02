module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! Read every compensated bridge at its physical lower sphere. The compensation is paid on the full diagram before the signed time is selected. -/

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

abbrev Bridge (F : Frame κ) := Fin F.ends.count × Fin F.ends.count


def scale (F : Frame κ) (b : Bridge F) (p : (κ × κ) × ℕ) :=
  F.rung (p.2+1) * (F.ends.left p.1.1 b.1 * F.ends.right p.1.2 b.2)

def chain (F : Frame κ) (b : Bridge F) (p : (κ × κ) × ℕ) :=
  F.bridge b.1 b.2 (p.2+1)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem scaled (h : F.Paid N F.bound) (b : Bridge F) (p : (κ × κ) × ℕ) :
    |scale F b p| * F.fee (chain F b p) ≤ F.bound :=
  h.bridge _ _ _ _ _

def block (o : F.Tables) (α : Wide) (h : F.Paid N F.bound) (z : Table.Map F.Tone) :
    Table.Map ((κ × κ) × ℕ) :=
  ∑ b : Bridge F, fixed o α F.bound_nonneg (scaled h b) z

def bridge (o : F.Tables) (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) (out : Bool) :
    Trace X (κ × κ) := fun s n x a p j =>
  ∑ b : Bridge F, PowerSeries.C (scale F b (p,j)) *
    Read.word o α R q s n x (start F N out a j) (chain F b (p,j))

theorem block_apply (h : F.Paid N F.bound) (o : F.Tables) (α : Wide)
    (z : Table.Map F.Tone) (p : κ × κ) (j : ℕ) :
    block o α h z (p,j) = F.rung (j+1) *
      ∑ b : Bridge F, (F.ends.left p.1 b.1 * F.ends.right p.2 b.2) *
        Read.scalar o α (F.bridge b.1 b.2 (j+1)) z := by
  rw [block,← Table.eval_apply,map_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Table.eval_apply,fixed_apply,scale,chain,mul_assoc]

theorem block_measured (hp : F.Paid N F.bound) (o : F.Tables) (α : Wide) :
    ∀ᶠ T in 𝓝 o, ∀ p : κ × κ, ∀ j,
      (F.ladders o).map T (α,j+1,p) =
        F.rung (j+1) * ∑ b : Bridge F, (F.ends.left p.1 b.1 * F.ends.right p.2 b.2) *
          Flow.value F.cost F.period_pos T α.width (F.bridge b.1 b.2 (j+1)) := by
  filter_upwards [(F.ladders o).eval] with T h p j
  have ht := h α (j+1,p)
  rw [show (F.ladders o).weight = Flow.Weight.one from rfl,Flow.Weight.one_level,
    mul_one,Frame.ladders_form hp] at ht
  exact ht

theorem Words.bridge (h : Words l w v o α R q) (hw : PositiveScale l w)
    (hf : Fit F) (hp : F.Paid N F.bound) (out : Bool) :
    Record l w v q (block o α hp) (Line.bridge o α R q N out) := by
  intro ρ σ hρ hσ
  unfold block Line.bridge
  refine Record.sum (P := κ × κ) univ (fun b : Bridge F => fixed o α F.bound_nonneg (scaled hp b))
    (fun b s n x a p j => PowerSeries.C (scale F b (p,j)) *
       Read.word o α R q s n x (start F N out a j) (chain F b (p,j))) ?_ hρ hσ
  intro b _
  exact h.template (g := chain F b) (m := scale F b) hw (fun a _ j => start F N out a j) (delay_bridge (P := κ × κ) hf N out b.1 b.2)
    F.bound_nonneg (scaled hp b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
