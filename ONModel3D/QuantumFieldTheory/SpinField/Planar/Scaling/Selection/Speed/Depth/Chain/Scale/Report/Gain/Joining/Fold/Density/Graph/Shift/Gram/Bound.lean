module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite template pairing costs an arbitrarily small exponential factor when each whole ordinary diagram is read at its own signed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset Network Meet Selection.Path Selection.Path.Series PowerSeries WordJet
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open Reconcile.Projection (rawGram raw_entry word_analytic gram_unit sample_origin)
open Meet.Resolvent (Sequence)
open Meet.Graph (Entries)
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

open Real (exp)
variable {ε δ m : ℝ}
variable {o : F.Tables} {u : Wide}

def Ordinary (l : Filter ℕ) (w : ℕ → ℝ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone)) (k : ℕ) :
    Prop := ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s → ∀ z : Flow.Family,
      Time.height F z ≤ B*window w s → testNorm k 1 (Read.word o u R p s n x a z) ≤
        Flow.load F.ratio.val F.cost u.val z * exp (ε*window w s)

theorem scale (k : ℕ) (t : ℝ) (f : Direction) :
    testNorm k 1 (t • f) = |t| * testNorm k 1 f := by
  rw [Screen.norm_sum,Screen.norm_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_smul,smul_eq_mul,abs_mul]

variable [Fintype κ] {k : ℕ}

theorem bound (hw : PositiveScale l w) (h : Ordinary l w o u R p k)
    (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      Entries (testNorm k 1) (bridgeMatrix F (Read.word o u R p s n x a) 0)
        (exp (ε*window w s)) := by
  let z (b : Fin F.ends.count × Fin F.ends.count) := F.bridge b.1 b.2 0
  let C := ∑ b, Time.height F (z b)
  let K (i j : κ) := ∑ b : Fin F.ends.count × Fin F.ends.count,
    |F.ends.left i b.1 * F.ends.right j b.2| * Flow.load F.ratio.val F.cost u.val (z b)
  have hK := eventually_all.mpr (fun i => eventually_all.mpr fun j => spend hw (half_pos hε) (K i j))
  filter_upwards [h (max B C) _ (half_pos hε),hw.large,hK] with s hs hw' he n hn x hx a ha i j
  have ha' := ha.trans (mul_le_mul_of_nonneg_right (le_max_left B C) (zero_le_one.trans hw'))
  have hb (b) : Time.height F (z b) ≤ max B C * window w s := by
    refine le_trans (le_mul_of_one_le_right (Time.height_nonneg _ _) hw') ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (zero_le_one.trans hw')
    exact single_le_sum (f := fun b => Time.height F (z b)) (fun _ _ => Time.height_nonneg _ _)
      (mem_univ b)
  rw [bridgeMatrix,Matrix.of_apply]
  refine (map_sum_le_sum _ _ _).trans ?_
  calc
    _ ≤ K i j * exp (ε/2 * window w s) := by
      unfold K
      rw [sum_mul]
      refine sum_le_sum fun b _ => ?_
      rw [scale,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs n hn x hx a ha' (z b) (hb b)) (abs_nonneg _)
    _ ≤ exp (ε/2*window w s) * exp (ε/2*window w s) :=
      mul_le_mul_of_nonneg_right (he i j) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
