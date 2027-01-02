module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Definition

/-! The center column uses the original time for the compensated point graph. Its geometric factor changes normalization only on the genuine inner leg. -/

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


def rooted (F : Frame κ) (i : Fin F.ends.count) (p : (κ × Fin 2) × ℕ) :=
  F.ends.left p.1.1 i * F.puff p.2

def leaf (F : Frame κ) (N : Tuning κ) (i : Fin F.ends.count) (p : (κ × Fin 2) × ℕ) :=
  F.pointChain N i p.1.2 p.2

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem amp_le (F : Frame κ) (u : Flow.Family) : F.diagram.amp u ≤ F.fee u :=
  le_mul_of_one_le_right (F.diagram.pos u).le
    (Real.one_le_exp (mul_nonneg zero_le_one (zero_le_one.trans (Flow.expense_nonneg F.ratio.val u.2))))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem rooted_paid (h : F.Paid N F.bound) (i : Fin F.ends.count) (p : (κ × Fin 2) × ℕ) :
    |rooted F i p| * F.fee (leaf F N i p) ≤ F.bound * F.bound := by
  rw [rooted,leaf,abs_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.point i p.1.2 p.2) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (amp_le F _) (abs_nonneg _)).trans
    (h.probe i p.1.1 p.1.2)) F.bound_nonneg

def center (o : F.Tables) (α : Wide) (h : F.Paid N F.bound)
    (z : Table.Map F.Tone) : Table.Map ((κ × Fin 2) × ℕ) :=
  ∑ i, fixed o α (mul_nonneg F.bound_nonneg F.bound_nonneg) (rooted_paid h i) z

def point (o : F.Tables) (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) : Trace X (κ × Fin 2) :=
  fun s n x a p j => ∑ i, PowerSeries.C (rooted F i (p,j)) *
    Read.word o α R q s n x a (leaf F N i (p,j))

theorem Words.point (h : Words l w v o α R q) (hw : PositiveScale l w)
    (hf : Fit F) (hF : F.Paid N F.bound) (hs : F.Soft N) (hp : 8 < F.period) :
    Record l w v q (center o α hF) (Line.point o α R q N) := by
  intro ρ σ hρ hσ
  unfold center Line.point
  refine Record.sum (P := κ × Fin 2) univ (fun i => fixed o α (mul_nonneg F.bound_nonneg F.bound_nonneg)
    (rooted_paid hF i)) (fun i s n x a p j => PowerSeries.C (rooted F i (p,j)) *
      Read.word o α R q s n x a (leaf F N i (p,j))) ?_ hρ hσ
  intro i _
  exact h.template (g := leaf F N i) (m := rooted F i) hw (fun a _ _ => a)
    (delay_point (P := κ × Fin 2) hf hs hp i Prod.snd)
    (mul_nonneg F.bound_nonneg F.bound_nonneg) (rooted_paid hF i)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ}

def extend (P : Type) [MeasurableSpace P] : Table.Map (Unit × ℕ) →L[ℝ] Table.Map (P × ℕ) :=
  pull (f := fun _ => ()) measurable_const (m := fun _ => 1) measurable_const
    zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem extend_apply (p : P) (j : ℕ) (Z : Table.Map (Unit × ℕ)) :
    extend P Z (p,j) = Z ((),j) := one_mul _

def anchor (o : F.Tables) (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (N : Tuning κ) : Trace X (κ × Fin 2) :=
  fun s n x a p j => point o α R q N s n x a p j *
    Power.trace o α R q ((N.soft:ℤ) + F.octave F.ends.unit.val) 0 s n x a () j

theorem Words.anchor (s : F.Solvable ι N r o V) (h : Words l w v o α R q)
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o α.width)))
    (hf : Fit F) (hF : F.Paid N F.bound) (hs : F.Soft N) (hp : 8 < F.period)
    (he : Record l w v q (Power.column α (F.geometric s.climb rfl))
      (Power.trace o α R q ((N.soft:ℤ) + F.octave F.ends.unit.val) 0)) :
    Record l w v q (fun z => Boundary.slice _ α
      ((Boundary.anchor s).map (F.put o α.width z))) (Line.anchor o α R q N) := by
  have hx : Record l w v q
      (fun z => extend (κ × Fin 2) (Power.column α (F.geometric s.climb rfl) z))
      (fun t n x a _ j => Power.trace o α R q ((N.soft:ℤ) + F.octave F.ends.unit.val)
        0 t n x a () j) := he.select hw (f := fun _ => ()) measurable_const
    (fun z => extend (κ × Fin 2) (Power.column α (F.geometric s.climb rfl) z))
      (fun z p j => extend_apply p j _)
  intro ρ σ hρ hσ
  refine Record.near (Record.times (h.point hw hf hF hs hp) hx hw) hw hq ho ?_ hρ hσ
  filter_upwards [(Flow.Slot.put_limit o α).eventually
    (Boundary.anchor_near s hF)] with z hz
  refine Table.ext fun ⟨⟨k,c⟩,j⟩ => ?_
  have hb := hz α k c j
  refine Eq.trans ?_ (hb.symm.trans (Boundary.level_apply j _ (k,c)))
  rw [Flow.times_apply,extend_apply,Power.column_apply,center,
    ← Table.eval_apply,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Table.eval_apply,fixed_apply,rooted,leaf,mul_assoc,Read.scalar]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
