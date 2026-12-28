module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Trace

/-!
# The flux equation makes the translated response harmonic

A fixed change of frame may be absorbed into the linear response.
The Ward identity gives both derivatives along each coordinate line.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace


variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Grading.Action W} {S : Finset Space} {F : Space → W →ₗ[ℝ] ℝ}
    {w : W} {x : Space}

theorem ward_of_frame (Q : Fin 3 → Module.End ℝ W) (E : Module.End ℝ W)
    (he : ∀ i x, Q i (E x) = E (A.P i x))
    (hf : ∀ t ∉ S, ∀ (i : Fin 3) (v : W),
      HasDerivAt (fun r : ℝ => F (t + r • basis i) v) (-F t (Q i v)) 0) :
    Ward A S (fun t => (F t).comp E) := by
  intro t ht i v
  simpa only [LinearMap.comp_apply,he] using hf t ht i (E v)

theorem Ward.line (h : Ward A S F) (i : Fin 3) (w : W) {r : ℝ}
    (hr : x + r • basis i ∉ S) :
    HasDerivAt (fun t : ℝ => F (x + t • basis i) w) (-F (x + r • basis i) (A.P i w)) r := by
  have he := (h _ hr i w).comp_of_eq r ((hasDerivAt_id' r).sub_const r) (by simp)
  convert he using 1
  · funext t
    rw [Function.comp_apply,add_assoc,← add_smul,add_sub_cancel]
  · rw [mul_one]

theorem Ward.second (h : Ward A S F) (hx : x ∉ S) (i : Fin 3) (w : W) :
    Second (fun t : ℝ => F (x + t • basis i) w) (F x (A.P i (A.P i w))) := by
  refine ⟨fun t => -F (x + t • basis i) (A.P i w),?_,?_⟩
  · have ht : Tendsto (fun r : ℝ => x + r • basis i) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun r : ℝ => x + r • basis i) by fun_prop).tendsto 0
    have hu := ht (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [hu] with r hr
    exact h.line i w hr
  · simpa only [neg_neg] using! (h x hx i (A.P i w)).neg

theorem Ward.trace (h : Ward A S F) (hx : x ∉ S) (hw : A.laplace w = 0) :
    TraceAt (fun t => F t w) x 0 := by
  refine ⟨_,fun i => h.second hx i w,?_⟩
  rw [← map_sum,show ∑ i, A.P i (A.P i w) = 0 from hw,map_zero]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
