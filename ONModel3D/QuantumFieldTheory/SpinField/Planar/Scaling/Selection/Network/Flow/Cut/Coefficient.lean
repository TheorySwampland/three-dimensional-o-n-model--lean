module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Approach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric majorants pass through fixed maps and finite sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter

variable {I ι X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {r : ℝ} {l : Filter I}

theorem Varies.sum {f : ι → I → ℕ → X} {g : ι → ℕ → X}
    (h : ∀ j, Varies l r (f j) (g j)) (s : Finset ι) :
    Varies l r (fun i n => ∑ j ∈ s, f j i n) (fun n => ∑ j ∈ s, g j n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => tendsto_const_nhds,0,le_rfl,Eventually.of_forall fun _ _ =>
      by rw [zero_mul,norm_zero]⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem Decay.sum {f : ι → ℕ → X} (h : ∀ j, Decay r (f j)) (s : Finset ι) :
    Decay r fun n => ∑ j ∈ s, f j n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,le_rfl,fun _ => by rw [zero_mul,norm_zero]⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

theorem Varies.post {f : I → ℕ → X} {g : ℕ → X} (h : Varies l r f g) (L : X →L[ℝ] Y) :
    Varies l r (fun i n => L (f i n)) (fun n => L (g n)) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨fun n => (L.continuous.tendsto _).comp (h.point n),‖L‖*C,by positivity,?_⟩
  filter_upwards [hc] with i hi n
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hi n) (norm_nonneg _))

theorem Decay.post {f : ℕ → X} (h : Decay r f) (L : X →L[ℝ] Y) :
    Decay r fun n => L (f n) := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨‖L‖*C,by positivity,fun n => ?_⟩
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _))

theorem Varies.scale {f : I → ℕ → ℝ} {g : ℕ → ℝ} (h : Varies l r f g) (x : X) :
    Varies l r (fun i n => f i n • x) (fun n => g n • x) :=
  h.post ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

theorem Decay.scale {f : ℕ → ℝ} (h : Decay r f) (x : X) :
    Decay r fun n => f n • x :=
  h.post ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
