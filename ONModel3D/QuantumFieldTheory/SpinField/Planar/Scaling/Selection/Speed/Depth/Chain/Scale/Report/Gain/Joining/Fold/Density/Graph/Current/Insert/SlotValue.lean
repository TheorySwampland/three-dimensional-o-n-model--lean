module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Select
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Insert one charged arm at exactly its inner period, restoring the diagram and the relative layer normalizations at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Joint.Change (solution)
open Network.Flow.Joint.Density (solution_rates unknown_form)
open scoped Classical Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    (s : F.Solvable ι N r o V) {α u : Wide} {τ : ℝ}
variable {δ ε ρ : ℝ}
open Real (exp)
open Time (Margin)
open Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open Network.Flow.Joint.Density (bridgeMatrix)
open PowerSeries (coeff)
open WordJet (Direction)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}

open PowerSeries (C)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem normal_price (α : Wide) (hτ : 0 < τ) (p : Hulled) (j : ℤ) (hj : active F p j) :
    normal F α τ p j * ((1/2:ℝ)^step F p j * (F.placed 1).level α (Flow.Room.tag p)) =
      Time.price F.long τ (phase F p) j := by
  have hp := (F.placed 1).level_pos α (Flow.Room.tag p)
  unfold active step at hj
  rw [Time.price,ite_eq_left hj,Time.factor,normal,step]
  field_simp

theorem row_eq (α : Wide) (hτ : 0 < τ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (t n : ℕ) (x : X) (a j : ℤ) (p : Hulled) (i : ι) (hp : Flow.Room.Terminal F F.bound p) :
    row s α τ R q t n x a j p i =
      C (Time.price F.long τ (phase F p) j) *
        assembled s α C (Read.word o α R q t n x a)
          (actual o α R q t n x (clock F (pick F (a,j,p,i)))) (pick F (a,j,p,i)) := by
  by_cases hj : active F p j
  · have ht : clock F (pick F (a,j,p,i)) = a+j := congrArg (a + ·) hj
    rw [row,ite_eq_left hj,← contraction s α p hp _ _ a _ i,← mul_assoc,← map_mul,
      normal_price α hτ p j hj,ht]
    rfl
  rw [row,ite_eq_right hj]
  unfold active step at hj
  rw [Time.price,ite_eq_right hj,map_zero,zero_mul]

theorem row_coeff (α : Wide) (h : Margin F δ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (t n k : ℕ) (x : X) (a j : ℤ) (p : Hulled) (i : ι) (hp : Flow.Room.Terminal F F.bound p) :
    pay F ρ ε a p * coeff k (row s α (Time.discount F δ) R q t n x a j p i) =
      weight F δ ρ ε (a,j,p,i) *
        coeff k (assembled s α C (Read.word o α R q t n x a)
          (actual o α R q t n x (clock F (pick F (a,j,p,i)))) (pick F (a,j,p,i))) := by
  rw [row_eq s α h.unit.1 R q t n x a j p i hp,PowerSeries.coeff_C_mul,weight,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
