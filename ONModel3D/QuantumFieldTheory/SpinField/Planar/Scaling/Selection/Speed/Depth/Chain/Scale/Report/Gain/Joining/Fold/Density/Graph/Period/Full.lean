module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Splice

/-! A single bounded drift multiplier controls all lags at once. This allows the period replacement inside a bounded reader whose choice of lag varies with the measured graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {P Q : Family ℕ X (Flow.Seq E)}
    {D : ℕ → Family ℕ X E}

private theorem part_sum (s : Finset ℕ)
    (h : ∀ d ∈ s, Modulo l w v (Move.read (part k d) P) (Move.read (part k d) Q)) :
    Modulo l w v (Move.read (∑ d ∈ s, part k d) P)
      (Move.read (∑ d ∈ s, part k d) Q) := by
  have h₀ (p : Family ℕ X (Flow.Seq E)) :
      Move.read (0 : Flow.Seq E →L[ℝ] Flow.Seq E) p = 0 := by
    funext a n
    ext1 x
    rfl
  have ha (A B : Flow.Seq E →L[ℝ] Flow.Seq E) (p : Family ℕ X (Flow.Seq E)) :
      Move.read (A+B) p = Move.read A p + Move.read B p := by
    funext a n
    ext1 x
    rfl
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,h₀,h₀]
    exact Modulo.refl _ _
  | @insert d s hd ih =>
    rw [sum_insert hd,ha,ha]
    exact (h d (mem_insert_self ..)).add
      (ih fun e he => h e (mem_insert_of_mem he))

set_option maxHeartbeats 1200000 in
theorem from_parts (hw : PositiveScale l w) (hk : k ≠ 0)
    (h : ∀ d < k, Modulo l w v (Move.read (stride k d) P) (Move.read (stride k d) Q)) :
    Modulo l w v P Q := by
  have hcomp (d : ℕ) (Z : Family ℕ X (Flow.Seq E)) :
      Move.read (part k d) Z = Move.read (splice k d) (Move.read (stride k d) Z) := by
    funext s n
    ext1 x
    rfl
  have hh := part_sum (P := P) (Q := Q) (k := k) (l := l) (w := w) (v := v) (range k) (by
    intro d hd
    rw [hcomp,hcomp]
    exact Move.read_modulo (splice k d) hw (h d (mem_range.mp hd)))
  have he (p : Family ℕ X (Flow.Seq E)) : Move.read (ContinuousLinearMap.id ℝ _) p = p := by
    funext a n
    ext1 x
    rfl
  rwa [assemble hk,he,he] at hh

variable [CompleteSpace E]

theorem repeated_stride (k d : ℕ) (hd : d < k) (q : Family ℕ X E) :
    Move.read (stride k d) (Move.read (repeated k) q) = Move.read copies q := by
  funext s n
  ext1 x
  refine Flow.Seq.ext fun i => ?_
  change stride k d (repeated k (q s n x)) i = copies (q s n x) i
  rw [stride_apply,gain,ite_eq_right hd.ne,one_smul,repeated_apply,copies_apply,discount,
    Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0 < k),Nat.div_eq_of_lt hd,Nat.zero_add]

theorem full_modulo (hw : PositiveScale l w) (hk : k ≠ 0)
    (he : Encodes k D P) (hm : Modulo l w v P (Move.read (advance k) P)) :
    Modulo l w v P (Move.read (repeated k) (D 0)) := by
  refine from_parts hw hk fun d hd => ?_
  rw [repeated_stride k d hd,← he.initial]
  exact settle hw hk hm hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
