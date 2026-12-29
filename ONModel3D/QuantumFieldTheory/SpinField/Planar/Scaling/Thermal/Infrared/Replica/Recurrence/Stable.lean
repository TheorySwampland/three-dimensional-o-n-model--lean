module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Inverse

/-! Inverse stability for a finite product of first differences
with roots in the open unit disk. The terminal estimate is on the sum
of norms. This permits recovery in a radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence

open Filter
open scoped Topology InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a q B D : ℝ} {x y : ℕ → E} {w : ℕ → F} {r : List ℝ}

def step (a : ℝ) (x : ℕ → E) (n : ℕ) : E := x (n+1) - a • x n

def apply : List ℝ → (ℕ → E) → ℕ → E
  | [], x => x
  | a :: r, x => apply r (step a x)

def Stable (r : List ℝ) := ∀ a ∈ r, a ∈ Set.Ico (0:ℝ) 1

theorem remove (ha : a ∈ Set.Ico (0:ℝ) 1)
    (h : Summable fun n => ‖step a x n‖) :
    Summable fun n => ‖x n‖ := by
  let B := ∑' n, ‖step a x n‖
  refine summable_of_sum_range_le (c := (‖x 0‖ + B)/(1-a)) (fun n => norm_nonneg _) ?_
  intro n
  have hs : (∑ i ∈ Finset.range n, (‖x (i+1)‖ - a * ‖x i‖)) ≤ B := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans
      (h.sum_le_tsum (Finset.range n) (fun _ _ => norm_nonneg _))
    have he := norm_sub_norm_le (x (i+1)) (a • x i)
    rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1] at he
  have ht := Finset.sum_range_sub (fun i => ‖x i‖) n
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  rw [Finset.sum_sub_distrib] at ht
  rw [le_div_iff₀ (sub_pos.mpr ha.2)]
  linarith only [hs,ht,norm_nonneg (x n)]

theorem recover (hr : Stable r)
    (h : Summable fun n => ‖apply r x n‖) : Summable fun n => ‖x n‖ := by
  induction r generalizing x with
  | nil => exact h
  | cons a r ih =>
    exact remove (hr _ List.mem_cons_self)
      (ih (x := step a x) (fun b hb => hr b (List.mem_cons_of_mem _ hb)) h)

theorem limit [CompleteSpace E] (hr : Stable r)
    (h : Summable fun n => ‖apply (1 :: r) x n‖) :
    ∃ z, Tendsto x atTop (𝓝 z) := by
  have hh := recover (x := step 1 x) hr h
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
  simpa only [step,one_smul,← dist_eq_norm,dist_comm] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence
end
