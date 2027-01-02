module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Rungs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Far

/-! Recover the static weighted ladder from the finite template contraction and its scalar sequence on one common neighborhood. -/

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
open Network.Flow.Joint.Density (bridgeMatrix)
open WordJet (Direction)
open scoped Classical Topology Matrix

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {v : Family ℕ X X} {N : Tuning κ} {out : Bool}
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (H : F.Solvable ι N r o V)

def static (u : Wide) (S : F.Quantity o ℕ) (hS : S.weight = Flow.Weight.one)
    (z : Table.Map F.Tone) :=
  Boundary.slice _ u ((Boundary.ladder H S hS).map (F.put o u.width z))

theorem weighted (u : Wide) (hF : F.Paid N F.bound)
    (S : F.Quantity o ℕ) (hS : S.weight = Flow.Weight.one) :
    ∀ᶠ z in 𝓝 (F.slice o u.width), ∀ (p : κ × κ) (j : ℕ),
      static H u S hS z (p,j) = contract H u hF z (p,j) * column u S z ((),j) := by
  have hw : (Boundary.ladder H S hS).weight = Flow.Weight.one := rfl
  filter_upwards [contract_form H u hF,column_formula u S hS,
    (Flow.Slot.put_limit o u).eventually (Boundary.ladder H S hS).eval] with z hc hs ht p j
  have he := ht u (p,j)
  rw [hw,Flow.Weight.one_level,mul_one] at he
  refine (Boundary.slice_apply u _ (p,j)).trans (he.trans ?_)
  exact congrArg₂ (· * ·) (hc p j).symm (hs j).symm

def repeatColumn (u : Wide) (S : F.Quantity o ℕ) (z : Table.Map F.Tone) :
    Table.Map ((κ × κ) × ℕ) :=
  Flow.pullback (fun p : (κ × κ) × ℕ => ((),p.2)) (measurable_const.prodMk measurable_snd)
    (fun _ => 1) measurable_const zero_le_one (fun _ => (abs_one (α := ℝ)).le)
    (column u S z)

omit [Fintype κ] [DiscreteMeasurableSpace κ] in
theorem repeat_apply (u : Wide) (S : F.Quantity o ℕ) (z : Table.Map F.Tone)
    (p : κ × κ) (j : ℕ) :
    repeatColumn u S z (p,j) = column u S z ((),j) := one_mul _

variable (hw : PositiveScale l w) (hfit : Flow.Fit F) (hF : F.Paid N F.bound)
    (hp : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))
    (h : Line.Words l w v o u R q) (hg : Inverted H l w v u R q)

include hw hfit hF hp ho h hg

theorem inward_record (ht : Line.Record l w v q (column u H.climb)
    (trace o u R q (N.soft + F.octave F.ends.unit.val) 1)) :
    Line.Record l w v q (static H u H.climb rfl) (inward o u R q N) := by
  intro ρ σ hρ hσ
  refine Line.Record.near (Line.Record.times (read_rung H hw hfit hF h hg false)
    (Line.Record.select ht hw (f := fun _ : (κ × κ) × ℕ => ()) measurable_const
      (repeatColumn u H.climb) (repeat_apply u H.climb)) hw) hw hp ho ?_ hρ hσ
  filter_upwards [weighted H u hF H.climb rfl] with z hz
  refine Table.ext fun ⟨p,j⟩ => ?_
  exact (congrArg (contract H u hF z (p,j) * ·)
    (repeat_apply u H.climb z p j)).trans (hz p j).symm

theorem outward_record :
    Line.Record l w v q (static H u (F.flat o) rfl) (outward o u R q N) := by
  intro ρ σ hρ hσ
  let m (p : (κ × κ) × ℕ) := (F.ratio.val^p.2)⁻¹
  have hm (p) : |m p| ≤ 1 := by
    unfold m
    rw [abs_of_pos (inv_pos.mpr (pow_pos F.ratio.property _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge)
  refine Line.Record.near (Line.Record.congr
    (Line.Record.pull (read_rung H hw hfit hF h hg true) hw
      (f := Prod.fst) (m := m) measurable_fst .of_discrete zero_le_one hm)
    (fun _ => rfl) (fun _ _ _ _ _ _ => mul_comm _ _)) hw hp ho ?_ hρ hσ
  filter_upwards [weighted H u hF (F.flat o) rfl] with z hz
  refine Table.ext fun ⟨p,j⟩ => ?_
  refine (mul_comm (m (p,j)) (contract H u hF z (p,j))).trans ?_
  exact (congrArg (contract H u hF z (p,j) * ·)
    (column_apply u (F.flat o) z j).symm).trans (hz p j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
