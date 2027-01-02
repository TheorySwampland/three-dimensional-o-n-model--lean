module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Near
import Mathlib.Tactic.Positivity

/-! Compensate each template word by its exact measured weight. The signed base period is a free parameter, and is selected before the breadth of the word is added. -/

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

theorem charge_le (F : Frame κ) (α : Wide) (w : Flow.Family) :
    Flow.load F.ratio.val F.cost α.val w ≤ F.fee w := by
  rw [Frame.fee,Flow.load,Flow.load]
  have h := Flow.markPrice_pos F.ratio.property
  have h' := F.cost_pos
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right α.le_one
      (zero_le_one.trans (Flow.expense_nonneg _ _)))) (by positivity)

variable [Countable P] [DiscreteMeasurableSpace P]
    {m : P × ℕ → ℝ} {g : P × ℕ → Flow.Family} {C : ℝ}

def site (F : Frame κ) (α : Wide) (hC : 0 ≤ C)
    (hp : ∀ b, |m b| * F.fee (g b) ≤ C) :
    Flow.Site F.ratio.val F.cost C (P × ℕ) where
  width _ := α.width
  family := g
  factor := m
  width_measurable := measurable_const
  family_measurable := .of_discrete
  factor_measurable := .of_discrete
  nonneg := hC
  positive _ := α.nonneg
  pays b := (mul_le_mul_of_nonneg_left (charge_le F α _) (abs_nonneg _)).trans (hp b)

def fixed (o : F.Tables) (α : Wide) (hC : 0 ≤ C)
    (hp : ∀ b, |m b| * F.fee (g b) ≤ C) (z : Table.Map F.Tone) : Table.Map (P × ℕ) :=
  (site F α hC hp).read F.ratio.property F.cost_pos F.period_pos (F.put o α.width z)

theorem fixed_apply (o : F.Tables) (α : Wide) (hC : 0 ≤ C)
    (hp : ∀ b, |m b| * F.fee (g b) ≤ C) (z : Table.Map F.Tone) (b : P × ℕ) :
    fixed o α hC hp z b = m b * Read.scalar o α (g b) z := by
  rw [fixed,Flow.Site.read_apply]
  rfl

theorem Words.template (h : Words l w v o α R q) (hw : PositiveScale l w)
    (e : ℤ → P → ℕ → ℤ)
    (hd : Delay (fun a p j => stamp F (e a p j,g (p,j))))
    (hC : 0 ≤ C) (hp : ∀ b, |m b| * F.fee (g b) ≤ C) :
    Record l w v q (fixed o α hC hp)
      (fun s n x a p j => PowerSeries.C (m (p,j)) *
        Read.word o α R q s n x (e a p j) (g (p,j))) := by
  let f : Index P → Row := fun b => (e b.1 b.2.1 b.2.2,g b.2)
  have hu (b : Row) := Flow.load_pos F.ratio.property F.cost_pos α.val b.2
  intro ρ σ hρ hσ
  refine Source.transfer h hw (fun b => inv_pos.mpr (hu b)) f m hd hC ?_
    (fixed o α hC hp) (fun z _ p j => fixed_apply o α hC hp z (p,j)) hρ hσ
  intro b
  rw [← div_eq_mul_inv,le_div_iff₀ (hu _)]
  exact (mul_le_mul_of_nonneg_left (charge_le F α _) (abs_nonneg _)).trans (hp b.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
