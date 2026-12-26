module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Innovation
import Mathlib.Tactic

/-! The compensated exponential for either direction of the mesh, with
arbitrary measurable dependence on the full observed part of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

variable [DecidableEq ι] {a : Fin m → Path m ι → State ι} {rev : Bool}
  {S : Finset (Fin m)} {j : Fin m}

def total (rev : Bool) (Δ : ℝ) (a : Fin m → Path m ι → State ι) (S : Finset (Fin m))
    (W : Sample m ι) :=
  ∑ j ∈ S, score Δ (a j (watch rev j W)) (innovation rev j W)

def Controlled (rev : Bool) (Δ : ℝ) (a : Fin m → Path m ι → State ι)
    (S : Finset (Fin m)) : Prop :=
  Integrable (fun W => Real.exp (total rev Δ a S W)) (law m ι Δ) ∧
    (∫ W, Real.exp (total rev Δ a S W) ∂law m ι Δ) ≤ 1

omit [DecidableEq ι] in
theorem empty_control (rev : Bool) (Δ : ℝ) (a : Fin m → Path m ι → State ι) :
    Controlled rev Δ a ∅ := by
  simp [Controlled,total]

theorem Controlled.extend (hs : Controlled rev Δ a S) (hΔ : 0 < Δ)
    (ha : ∀ k, Measurable (a k)) (hj : ∀ k ∈ S, earlier rev k j) :
    Controlled rev Δ a (insert j S) := by
  let f (y : Path m ι) := ∑ k ∈ S, score Δ (a k (restrict rev k y)) (diff rev k y)
  have hf : Measurable f := by
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have ha' := (ha k).comp (continuous_restrict rev k).measurable
    have hd := (continuous_diff (ι := ι) rev k).measurable
    unfold score
    exact Finset.measurable_fun_sum _ fun i _ => by
      have hm := (measurable_pi_apply i).comp ha'
      exact (hm.mul ((measurable_pi_apply i).comp hd)).sub
        ((hm.pow_const 2).const_mul _)
  have he (W : Sample m ι) : total rev Δ a S W = f (watch rev j W) := by
    refine sum_congr rfl fun k hk => ?_
    rw [restrict_watch (hj k hk),diff_watch (hj k hk)]
  have h := hs
  unfold Controlled at h
  simp only [he] at h
  have hv := scale_bounds rev j hΔ
  obtain ⟨hi,hu⟩ := exp_step (continuous_watch rev j).measurable
    (innovation_preserving hΔ rev j) (innovation_indep hΔ rev j) hv.1 hv.2 hf (ha j) h.1
  have hj' : j ∉ S := fun h => earlier_ne (hj j h) rfl
  have ht (W : Sample m ι) : total rev Δ a (insert j S) W =
      f (watch rev j W) + score Δ (a j (watch rev j W)) (innovation rev j W) := by
    rw [← he,total,total,sum_insert hj',add_comm]
  unfold Controlled
  simp only [ht]
  exact ⟨hi,hu.trans h.2⟩

theorem exponential (hΔ : 0 < Δ) (ha : ∀ j, Measurable (a j)) (rev : Bool)
    (S : Finset (Fin m)) : Controlled rev Δ a S := by
  cases rev
  · induction S using Finset.induction_on_max with
    | empty => exact empty_control _ _ _
    | insert j S hj ih => exact ih.extend hΔ ha hj
  induction S using Finset.induction_on_min with
  | empty => exact empty_control _ _ _
  | insert j S hj ih => exact ih.extend hΔ ha hj

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
