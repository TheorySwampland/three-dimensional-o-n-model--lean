module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Analysis.Analytic.Constructions

/-! Evaluate every word before assembling the Gram operator. Analyticity
is needed only coordinatewise, so the input times can vary with the
ordered pair of templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}

theorem word_analytic (o : F.Tables) (u : Wide) (w : Flow.Family) (x : Table.Map F.Tone) :
    AnalyticAt ℝ (fun z => Flow.value F.cost F.period_pos (F.put o u.width z) u.width w) x := by
  by_cases hw : w.1 = 0
  · simp only [Flow.value,ite_eq_left hw]
    exact analyticAt_const
  simp only [Flow.value,ite_eq_right hw]
  refine analyticAt_const.mul ?_
  let k := (u.width,Flow.shrink F.ratio.val F.period F.period_pos w)
  by_cases h : ∃ t : Flow.Width × Flow.Index F.protect F.ratio.val F.period, Prod.map id Subtype.val t = k
  · obtain ⟨t,ht⟩ := h
    change AnalyticAt ℝ (fun z => Flow.out (F.put o u.width z) k) x
    rw [← ht]
    simp only [Flow.out,Flow.injective_index.extend_apply]
    exact ((Table.eval t).analyticAt _).comp (Flow.Slot.put_analytic o u x)
  have he : (fun z => Flow.out (F.put o u.width z) k) = fun _ => (0:ℝ) :=
    funext fun _ => Function.extend_apply' _ _ _ h
  change AnalyticAt ℝ (fun z => Flow.out (F.put o u.width z) k) x
  rw [he]
  exact analyticAt_const

theorem matrix_analytic (F : Frame κ) (Y : X → Flow.Family → ℝ) (z : X)
    (hY : ∀ w, AnalyticAt ℝ (fun y => Y y w) z) (n : ℕ) (i j : κ) :
    AnalyticAt ℝ (fun y => bridgeMatrix F (Y y) n i j) z := by
  simp only [bridgeMatrix,Matrix.of_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun q _ => analyticAt_const.mul (hY _)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

def rawGram (F : Frame κ) (Y : Flow.Family → ℝ) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  Flow.matrix (Flow.bounded (fun p : κ × κ => bridgeMatrix F Y 0 p.1 p.2))

theorem raw_entry (F : Frame κ) (Y : Flow.Family → ℝ) (i j : κ) :
    Flow.entry i j (rawGram F Y) = bridgeMatrix F Y 0 i j := by
  rw [rawGram,Flow.entry_matrix,Flow.bounded_finite]

theorem gram_analytic (F : Frame κ) (Y : X → Flow.Family → ℝ) (z : X)
    (hY : ∀ w, AnalyticAt ℝ (fun y => Y y w) z) :
    AnalyticAt ℝ (fun y => rawGram F (Y y)) z := by
  have h (y : X) : rawGram F (Y y) = ∑ q : κ × κ,
      bridgeMatrix F (Y y) 0 q.1 q.2 • Flow.cell q.1 q.2 := by
    simpa only [raw_entry] using (Flow.Cut.matrix_expansion (rawGram F (Y y))).symm
  simp only [h]
  exact Finset.analyticAt_fun_sum _ fun q _ =>
    (matrix_analytic F Y z hY 0 q.1 q.2).smul analyticAt_const

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)

include B in
theorem gram_unit (hp : F.Paid N F.bound) : IsUnit (rawGram F V) := by
  have h : (F.pairing o).form V = fun p : κ × κ => bridgeMatrix F V 0 p.1 p.2 := by
    funext p
    exact Flow.Frame.pairing_form hp o V p.1 p.2
  unfold rawGram
  rw [← h]
  exact B.pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
