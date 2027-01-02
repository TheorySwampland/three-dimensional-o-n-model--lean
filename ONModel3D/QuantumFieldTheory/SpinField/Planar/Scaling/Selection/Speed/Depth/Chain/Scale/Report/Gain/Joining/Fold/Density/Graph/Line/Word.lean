module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Table
import Mathlib.Tactic.Ring

/-! The ordinary chart gives a single measured source for all signed offsets and all families, including the empty family. -/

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

def Words (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (o : F.Tables) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone)) :=
  Source l w v q (stamp F)
    (fun b => (Flow.load F.ratio.val F.cost α.val b.2)⁻¹)
    (fun z b => Read.scalar o α b.2 z)
    (fun s n x b => Read.word o α R q s n x b.1 b.2)

theorem words (o : F.Tables) (α : Wide)
    (hmove : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hq : BoundedCoeff l q) (ht : Translates l w d q (fun s => q (s+1))) :
    Words l w v o α R q := by
  intro ξ hξ
  obtain ⟨A,hA,hm,he⟩ := Shift.table o α hξ hmove hf hq ht
  refine ⟨A,Shift.reference o α hξ q,_,hA,Shift.reference_eval o α hξ hq,hm,?_,?_⟩
  · intro z b
    rw [Shift.ordinary_apply,Shift.fee,div_eq_mul_inv]
    rfl
  intro C
  obtain ⟨d,hd⟩ := exists_nat_ge C
  have hw := (hmove 1).positive
  have hJ := (hmove 1).common
  filter_upwards [hw.large,(Contact.room hw hJ.nonneg hJ.room).graphs d] with s hs h
  rintro n i hi x ⟨a,z⟩ hz
  have hb : ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact hz.trans ((mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)).trans h)
  simpa only [Shift.fee,div_eq_mul_inv] using he s n i hi x a z hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
