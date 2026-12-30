module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Matrix
import Mathlib.Tactic.Ring

/-! Finite real test vectors define symmetric operators, with arbitrary real coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def synth (p : ι → E) : (ι → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (p i)

theorem synth_apply (p : ι → E) (x : ι → ℝ) : synth p x = ∑ i, x i • p i := by
  rw [synth,_root_.sum_apply]
  rfl

open scoped Classical in
theorem synth_single (p : ι → E) (i : ι) : synth p (Pi.single i 1) = p i := by
  rw [synth_apply]
  simp [Pi.single_apply,ite_smul]

theorem pair_entry (p : κ → E) (q : ι → E) (i : κ) (j : ι) :
    entry i j ((probe p).comp (synth q)) = ⟪p i,q j⟫_ℝ := by
  rw [entry_apply,ContinuousLinearMap.comp_apply,synth_single]
  rfl

theorem step_entry (p : κ → E) (q : ι → E) (T : E →L[ℝ] E) (i : κ) (j : ι) :
    entry i j (((probe p).comp T).comp (synth q)) = ⟪p i,T (q j)⟫_ℝ := by
  rw [entry_apply,ContinuousLinearMap.comp_apply,synth_single]
  rfl

def diagonal (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ι → ℝ :=
  ContinuousLinearMap.pi fun i =>
    w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

def weighted (p : ι → E) (w : ι → ℝ) : (ι → ℝ) →L[ℝ] E :=
  (synth p).comp (diagonal w)

theorem weighted_apply (p : ι → E) (w : ι → ℝ) (x : ι → ℝ) :
    weighted p w x = ∑ i, (w i * x i) • p i := by
  rw [weighted,ContinuousLinearMap.comp_apply,synth_apply]
  rfl

def expansion (p : ι → E) (w : ι → ℝ) := (weighted p w).comp (probe p)

theorem expansion_apply (p : ι → E) (w : ι → ℝ) (x : E) :
    expansion p w x = ∑ i, (w i * ⟪p i,x⟫_ℝ) • p i :=
  weighted_apply p w (probe p x)

theorem expansion_symm (p : ι → E) (w : ι → ℝ) : Symmetric (expansion p w) := by
  intro x y
  rw [expansion_apply,expansion_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (p i)]
  ring

theorem Symmetric.sub {T S : E →L[ℝ] E} (ht : Symmetric T) (hs : Symmetric S) :
    Symmetric (T-S) := by
  intro x y
  rw [_root_.sub_apply,_root_.sub_apply,inner_sub_left,inner_sub_right,ht,hs]

theorem expansion_kills {p : ι → E} {v : E} {P : Submodule ℝ E}
    (hp : ∀ i, p i = v ∨ ∀ x ∈ P, ⟪p i,x⟫_ℝ = 0) (w : ι → ℝ) :
    Kills (expansion p w) v P := by
  intro x hx hz
  rw [expansion_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : ⟪p i,x⟫_ℝ = 0 := (hp i).elim (fun h => h ▸ hz) (fun h => h x hx)
  rw [hi,mul_zero,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
