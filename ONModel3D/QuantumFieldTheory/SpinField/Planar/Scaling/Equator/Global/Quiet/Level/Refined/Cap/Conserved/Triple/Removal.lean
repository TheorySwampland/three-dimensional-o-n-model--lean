module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Split
import Mathlib.Tactic.Positivity

/-! If a stable subspace has no vectors in the three possible output spins, it has no vector of the given input spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


theorem Adjacent.zero {S T J : Module.End ℝ E} (h : Adjacent S T J)
    {W : Submodule ℝ E} (hj : ∀ x ∈ W, J x ∈ W)
    (hs : 0 < s) {x : E} (hx : x ∈ W) (he : S x = weight s • x)
    (hz : ∀ t ∈ ({s-1,s,s+1} : Set ℝ), ∀ v ∈ W, T v = weight t • v → v = 0) :
    x = 0 := by
  have h₀ := hj _ hx
  have h₁ := hj _ h₀
  have hm := W.smul_mem (weight s) hx
  have hl := hz (s-1) (by simp) _ (W.sub_mem h₁ (W.smul_mem (s+1) h₀)) (h.low_spin he)
  have hc := hz s (by simp) _ (W.sub_mem (W.sub_mem h₁ h₀) hm) (h.mid_spin he)
  have hh := hz (s+1) (by simp) _ (W.add_mem h₁ (W.smul_mem s h₀)) (h.high_spin he)
  have heq := Adjacent.collect J s x
  unfold Adjacent.low Adjacent.mid Adjacent.high at heq
  rw [hl,hc,hh,smul_zero,smul_zero,smul_zero,sub_zero,add_zero] at heq
  exact (smul_eq_zero.mp heq).resolve_left (by positivity)

def coordinates (W : Submodule ℝ E) : Submodule ℝ (Space E) where
  carrier := {u | ∀ i, u i ∈ W}
  zero_mem' := fun _ => W.zero_mem
  add_mem' := fun hx hy i => W.add_mem (hx i) (hy i)
  smul_mem' := fun c _ hx i => W.smul_mem c (hx i)

theorem mem_coordinates {W : Submodule ℝ E} {v : Space E} :
    v ∈ coordinates W ↔ ∀ i, v i ∈ W := Iff.rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
