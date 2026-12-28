module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Lift
public import Mathlib.Analysis.Normed.Operator.Extend

/-! A single bounded linear choice of the radial vector on a whole
local space, with a common exterior testing rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter
open scoped Topology RealInnerProductSpace

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : ι → H} {V : ι → E} {S : Submodule ℝ H}

def inclusion (hs : S = (Submodule.span ℝ (Set.range f)).topologicalClosure) :
    (ι →₀ ℝ) →ₗ[ℝ] S :=
  (Finsupp.linearCombination ℝ f).codRestrict S fun p => by
    rw [hs, ← Finsupp.range_linearCombination]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ p)

theorem inclusion_dense (hs : S = (Submodule.span ℝ (Set.range f)).topologicalClosure) :
    DenseRange (inclusion hs) := by
  intro x
  apply closure_subtype.mpr
  rw [← Set.range_comp]
  have hx := hs.le x.property
  rw [← Finsupp.range_linearCombination] at hx
  exact hx

variable [CompleteSpace E] (hs : S = (Submodule.span ℝ (Set.range f)).topologicalClosure)
    (hi : ∀ i j, ⟪g i,g j⟫ = ⟪f i,f j⟫)
    (hc : ∀ i j, ⟪V i,V j⟫ = ⟪f i,g j⟫)

def linear (hs : S = (Submodule.span ℝ (Set.range f)).topologicalClosure) (V : ι → E) :
    S →L[ℝ] E :=
  (Finsupp.linearCombination ℝ V).extendOfNorm (inclusion hs)

include hi hc

theorem linear_norm (x : S) : ‖linear hs V x‖ ≤ ‖x‖ := by
  simpa only [one_mul, linear] using LinearMap.norm_extendOfNorm_apply_le
    (f := Finsupp.linearCombination ℝ V) (inclusion_dense hs) 1
    (fun p => (contract hi hc p).trans_eq (one_mul ‖inclusion hs p‖).symm) x

theorem linear_apply (p : ι →₀ ℝ) :
    linear hs V (inclusion hs p) = Finsupp.linearCombination ℝ V p :=
  LinearMap.extendOfNorm_eq (inclusion_dense hs)
    ⟨1,fun t => (contract hi hc t).trans_eq (one_mul ‖inclusion hs t‖).symm⟩ p

theorem test (P : S) {q : H} {v : E} (hq : ∀ i, ⟪f i,q⟫ = ⟪V i,v⟫) :
    ⟪(P:H),q⟫ = ⟪linear hs V P,v⟫ := by
  refine (inclusion_dense hs).induction_on (p := fun x : S =>
    ⟪(x:H),q⟫ = ⟪linear hs V x,v⟫) P (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
  rw [linear_apply hs hi hc]
  change ⟪Finsupp.linearCombination ℝ f p,q⟫ = _
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, real_inner_smul_left, hq]

theorem single (P : S) (i : ι) (hp : (P:H) = f i) : linear hs V P = V i := by
  have he : P = inclusion hs (Finsupp.single i 1) := by
    apply Subtype.ext
    change (P:H) = Finsupp.linearCombination ℝ f (Finsupp.single i 1)
    rw [Finsupp.linearCombination_single, one_smul, hp]
  rw [he, linear_apply hs hi hc, Finsupp.linearCombination_single, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end
