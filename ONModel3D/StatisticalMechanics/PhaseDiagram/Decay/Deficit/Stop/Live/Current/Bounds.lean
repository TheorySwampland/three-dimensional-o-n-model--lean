module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Current.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Static
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Change

/-! Current estimates on a cut. The change of initial density is paid in
square norm, separately from the zero-field input and the subsequent change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

theorem sum_three {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (A B C : Matrix V W ℝ) (P : V → W → Prop) :
    norm 4 (Low.keep P A) ≤ norm 4 (Low.keep P (A-B)) +
      norm 2 (Low.keep P (B-C)) + norm 4 (Low.keep P C) := by
  have h := Schatten.norm_add_le (p := 4) (by norm_num)
    (Low.keep P (A-B) + Low.keep P (B-C)) (Low.keep P C)
  rw [← Low.keep_add,← Low.keep_add,sub_add_sub_cancel,sub_add_cancel] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [show A-C = A-B+(B-C) by abel,Low.keep_add]
  exact (Schatten.norm_add_le (by norm_num) _ _).trans
    (add_le_add le_rfl (Schatten.norm_four_le_two _))

theorem mark_swap {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V (V × V) ℝ}
    (hs : ∀ x y z, M x (y,z) = M y (x,z)) (I : V → Prop) :
    norm 2 (Low.keep (fun x _ => I x) M) = norm 2 (Low.keep (fun _ p => I p.1) M) := by
  rw [← Low.norm_two_swap]
  refine congrArg (norm 2) (Matrix.ext fun x p => ?_)
  simp only [Low.keep,Matrix.of_apply,hs p.1 x p.2]

variable {F : Low.Flow ↥(slab s w R) K} {b : ℝ}

theorem Errors.pair_bound (h : Errors F i j ν δ σ) (hF : F.Symmetric)
    (hS : Static (F.rebase (pair i j ν R s w) (triple i j ν R s w)) b)
    (hb : 0 ≤ b) (hδ : δ ≤ 1/32) (e : ↥(slab s w R) → ℕ) (I : Mark R) :
    norm 4 (Low.keep (fun x _ => Lift.test (I.label s w) x) (F.frozenTwo e)) ≤
      Low.changeTwo F e (Lift.test (I.label s w)) + (4 * σ + b) * I.size^δ := by
  have hf (x y) : F.frozenTwo e x y = F.frozenTwo e y x := by
    simp only [Low.Flow.frozenTwo,Matrix.of_apply]
    rw [min_comm (e x),hF.two]
  rw [← mark_transpose (by norm_num : (1:ℝ)<4) hf,add_mul,← add_assoc]
  refine (sum_three _ (Matrix.of (F.two 0)) (Zero.two i j ν R s w) _).trans
    (add_le_add (add_le_add le_rfl (h.two I)) ?_)
  have h₁ := (hS.marked hb hδ I).1
  rw [Low.Flow.rebase_two_zero] at h₁
  exact h₁

theorem Errors.triple_bound (h : Errors F i j ν δ σ) (hF : F.Symmetric)
    (hS : Static (F.rebase (pair i j ν R s w) (triple i j ν R s w)) b)
    (hb : 0 ≤ b) (hδ : δ ≤ 1/32) (e : ↥(slab s w R) → ℕ) (I : Mark R) :
    norm 4 (Low.keep (fun x _ => Lift.test (I.label s w) x) (F.frozenThree e)) ≤
      Low.changeThree F e (Lift.test (I.label s w)) + (4 * σ + b) * I.size^δ := by
  have hf (x y z) : (Low.initThree F - Zero.three i j ν R s w) x (y,z) =
      (Low.initThree F - Zero.three i j ν R s w) y (x,z) := by
    simp only [Matrix.sub_apply,Low.initThree,Zero.three,Matrix.of_apply]
    exact congrArg₂ (· - ·) (hF.swap 0 x y z) (triple_swap (i := i) (j := j) (ν := ν) x y z)
  rw [add_mul,← add_assoc]
  refine (sum_three _ (Low.initThree F) (Zero.three i j ν R s w) _).trans
    (add_le_add (add_le_add (Schatten.norm_four_le_two _) ((mark_swap hf _).trans_le (h.three I))) ?_)
  have h₁ := (hS.marked hb hδ I).2
  simp only [Low.startThree,Low.initThree,Low.Flow.rebase_three_zero] at h₁
  exact (le_add_of_nonneg_right (Schatten.norm_nonneg 4 _)).trans h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
