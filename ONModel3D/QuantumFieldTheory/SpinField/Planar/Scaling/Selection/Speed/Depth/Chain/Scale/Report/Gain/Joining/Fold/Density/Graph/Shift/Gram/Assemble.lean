module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Through

/-! Assemble the finite collection of separately timed Gram words. The common window is fixed before any Taylor degree or direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit)
open Meet.Resolvent (Sequence)
open Move
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {B : ℝ}

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {v : Family ℕ X X} {d : ℕ → X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ
local notation "Pair" => Fin F.ends.count × Fin F.ends.count
variable {o : F.Tables} {u : Wide} {V : Flow.Family → ℝ}

theorem assemble (hV : Flow.Steady F.cost F.period_pos o V)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h : Track.State l w v (Track.visit w J R p) p (F.slice o u.width)) :
    ∃ (D : ℤ → Family ℕ X (Op)) (P : Family ℕ X (Op)),
      Track.State l w v D P (rawGram F V) ∧
      Evaluates l w p (fun z => rawGram F (fun b => Read.scalar o u b z)) P ∧
      ∀ B : ℝ, ∀ᶠ s in l, ∀ n (x : X) (a : ℤ), |(a:ℝ)| ≤ B*window w s →
        Track.Through n (Track.matrix (D a) s x)
          (bridgeMatrix F (Read.word o u R p s n x a) 0) := by
  let word (b : Pair) := F.bridge b.1 b.2 0
  choose D P hd he hr using fun b : Pair => Track.word (u := u) hV hw hJ h (word b)
  let L (b : Pair) (j : ℤ) := Move.read (gate F b) (D b j)
  let M (b : Pair) := Move.read (gate F b) (P b)
  have hk : Track.State l w v (∑ b, L b) (∑ b, M b) (∑ b, gate F b (V (word b))) :=
    Track.State.sum hw univ fun b _ => (hd b).read hw (gate F b)
  rw [show (∑ b, gate F b (V (word b))) = rawGram F V from gate_sum _ _] at hk
  refine ⟨_,_,hk,?_,fun B => ?_⟩
  · have ha : Evaluates l w p (fun z => ∑ b, gate F b (Read.scalar o u (word b) z)) (∑ b, M b) :=
      eval_sum h.bounded univ fun b _ => eval_map (gate F b) (he b)
    have hb : (fun z => ∑ b, gate F b (Read.scalar o u (word b) z)) =
        (fun z => rawGram F (fun b => Read.scalar o u b z)) :=
      funext fun z => gate_sum F (fun b => Read.scalar o u b z)
    rw [hb] at ha
    exact ha
  filter_upwards [eventually_all.mpr (fun b => hr b B)] with s hs n x a ha k hk i j
  let ev : (ℤ → Family ℕ X (Op)) →+ ℝ :=
    { toFun := fun A => Flow.entry i j (A a s k (fun _ => x))
      map_zero' := map_zero (Flow.entry i j)
      map_add' := fun A B => map_add (Flow.entry i j) (A a s k (fun _ => x)) (B a s k (fun _ => x)) }
  rw [Track.element,bridgeMatrix,Matrix.of_apply,map_sum]
  refine (map_sum ev L univ).trans (Finset.sum_congr rfl fun b _ => ?_)
  change Flow.entry i j (gate F b (D b a s k (fun _ => x))) = _
  rw [gate_entry,hs b n k hk x a ha,coeff_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
