module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
import Mathlib.Tactic.Positivity

/-! Bounded signed arrays. Both copies of the origin use the same value. This convention allows one to pass between the two weighted half-lines and a single integer axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

def strand (f : ℤ → U →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C)
    (a : ℕ → ℤ) : U →L[ℝ] Flow.Seq E :=
  let h : ∀ (x : U) (n : ℕ), ‖f (a n) x‖ ≤ C * ‖x‖ := fun x n =>
    ((f (a n)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg x))
  LinearMap.mkContinuous
    ⟨⟨fun x => Flow.Seq.of (fun n => f (a n) x) _ (h x),
      fun x y => Flow.Seq.ext fun n => map_add (f (a n)) x y⟩,
      fun c x => Flow.Seq.ext fun n => map_smul (f (a n)) c x⟩ C fun x =>
        Flow.Seq.norm_of (by positivity) (h x)

def array (f : ℤ → U →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) :
    U →L[ℝ] Both E :=
  (strand f hC hf (fun j => j)).prod (strand f hC hf (fun j => -(j:ℤ)))

theorem array_read (f : ℤ → U →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C)
    (u : U) (n : ℤ) : branch n (array f hC hf u) = f n u := by
  change branch n (strand f hC hf (fun j => j) u,
    strand f hC hf (fun j => -(j:ℤ)) u) = _
  cases n with
  | ofNat i => rw [branch_nat]; rfl
  | negSucc i => rw [branch_neg]; rfl

theorem array_bound (f : ℤ → U →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) :
    ‖array f hC hf‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [Prod.norm_def]
  have h (n : ℤ) : ‖f n x‖ ≤ C * ‖x‖ :=
    ((f n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _))
  exact max_le (Flow.Seq.norm_of (by positivity) (fun i : ℕ => h i))
    (Flow.Seq.norm_of (by positivity) (fun i : ℕ => h (-(i:ℤ))))

def matched (a : Both E) : Prop := a.2 0 = a.1 0

theorem array_matched (f : ℤ → U →L[ℝ] E) (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C)
    (x : U) : matched (array f hC hf x) := by
  change f (-(0:ℤ)) x = f 0 x
  rw [neg_zero]

theorem both_ext {a b : Both E} (ha : matched a) (hb : matched b)
    (he : ∀ n, branch n a = branch n b) : a = b := by
  have hp (i : ℕ) : a.1 i = b.1 i := by
    rw [← branch_nat a.1 a.2,← branch_nat b.1 b.2]
    exact he _
  refine Prod.ext (Flow.Seq.ext hp) (Flow.Seq.ext fun i => ?_)
  cases i with
  | zero => exact ha.trans ((hp _).trans hb.symm)
  | succ i =>
    rw [← branch_neg a.1 a.2,← branch_neg b.1 b.2]
    exact he _

theorem branch_norm (n : ℤ) : ‖branch (E := E) n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
    (branch_bound a n).trans_eq (one_mul _).symm

def sync : Both E →L[ℝ] Both E := array branch zero_le_one branch_norm

theorem sync_read (a : Both E) (n : ℤ) : branch n (sync a) = branch n a :=
  array_read ..

theorem sync_matched (a : Both E) : matched (sync a) := array_matched ..

theorem sync_fixed {a : Both E} (ha : matched a) : sync a = a :=
  both_ext (sync_matched _) ha (sync_read _)

theorem sync_sync : sync.comp (sync (E := E)) = sync :=
  ContinuousLinearMap.ext fun a => sync_fixed (sync_matched a)

theorem sync_bound (a : Both E) (hC : 0 ≤ C) (ha : ∀ n, ‖branch n a‖ ≤ C) :
    ‖sync a‖ ≤ C := by
  rw [Prod.norm_def]
  exact max_le ((BoundedContinuousFunction.norm_le hC).mpr fun i => ha (.ofNat i))
    ((BoundedContinuousFunction.norm_le hC).mpr fun i => ha (-(i:ℤ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
