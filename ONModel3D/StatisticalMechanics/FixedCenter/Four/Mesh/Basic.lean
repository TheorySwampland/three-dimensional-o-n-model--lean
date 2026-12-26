module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Definition
import Mathlib.Tactic

/-! Continuity, the increment identity and probability laws of the equal-step mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

theorem X_zero (W : Sample m ι) : X W 0 = 0 := by simp [X]

theorem X_last (W : Sample m ι) : X W m = ∑ j, W j := by
  simp [X]

theorem X_succ (W : Sample m ι) (j : Fin m) :
    X W (j.val+1) = X W j.val + W j := by
  have he : (univ.filter (fun k : Fin m => k.val < j.val+1)) =
      insert j (univ.filter (fun k : Fin m => k.val < j.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [X, X, he, sum_insert (by simp), add_comm]

theorem X_apply (W : Sample m ι) (k : ℕ) (i : ι) :
    X W k i = ∑ l : Fin m with l.val < k, W l i :=
  Finset.sum_apply _ _ _

theorem continuous_X (k : ℕ) : Continuous (fun W : Sample m ι => X W k) :=
  continuous_finsetSum _ fun j _ => continuous_apply j

theorem continuous_residual (j : Fin m) :
    Continuous (fun W : Sample m ι => residual W j) := by
  refine continuous_pi fun i => ?_
  exact ((continuous_apply i).comp (continuous_X j.val)).sub
    (((continuous_apply i).comp (continuous_X (j.val+1))).const_mul _)

theorem continuous_maximum (i : ι) : Continuous (fun W : Sample m ι => maximum W i) := by
  exact Continuous.finset_sup'_apply (f := fun k : Fin (m+1) => fun W : Sample m ι => |X W k.val i|) univ_nonempty
    (fun k _ => ((continuous_apply i).comp (continuous_X k.val)).abs)

theorem abs_X_le (W : Sample m ι) (i : ι) {k : ℕ} (hk : k ≤ m) :
    |X W k i| ≤ maximum W i :=
  Finset.le_sup' (fun l : Fin (m+1) => |X W l.val i|) (mem_univ ⟨k,Nat.lt_succ_of_le hk⟩)

variable [Fintype ι]

instance step_probability : IsProbabilityMeasure (step ι Δ) := by
  unfold step
  infer_instance

instance law_probability : IsProbabilityMeasure (law m ι Δ) := by
  unfold law
  infer_instance

theorem increment_preserving (Δ : ℝ) (j : Fin m) :
    MeasurePreserving (fun W => W j) (law m ι Δ) (step ι Δ) :=
  measurePreserving_eval (fun _ : Fin m => step ι Δ) j

theorem coordinate_preserving (Δ : ℝ) (i : ι) :
    MeasurePreserving (fun y => y i) (step ι Δ) (gaussianReal 0 Δ.toNNReal) :=
  measurePreserving_eval (fun _ : ι => gaussianReal 0 Δ.toNNReal) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
