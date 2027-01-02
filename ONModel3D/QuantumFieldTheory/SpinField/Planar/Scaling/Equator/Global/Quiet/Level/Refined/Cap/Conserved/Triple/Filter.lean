module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! A constrained angular splitting only needs invariance of the source eigenspace under its shifted coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


theorem Adjacent.image {S T J : Module.End ℝ E} (h : Adjacent S T J)
    {W U : Submodule ℝ E} (hj : ∀ x ∈ W, S x = weight s • x → T x ∈ W)
    (hs : 0 < s) {x : E} (hx : x ∈ W) (he : S x = weight s • x)
    (hz : ∀ t ∈ ({s-1,s,s+1} : Set ℝ), ∀ v ∈ W, T v = weight t • v → v ∈ U) :
    x ∈ U := by
  have hk (v) (hv : v ∈ W) (hc : S v = weight s • v) : J v ∈ W := by
    have hm := hj v hv hc
    rw [h.diff,hc] at hm
    exact (Submodule.smul_mem_iff W (by norm_num : (2:ℝ) ≠ 0)).mp
      ((W.add_mem_iff_right (W.smul_mem _ hv)).mp hm)
  have h₀ := hk _ hx he
  have h₁ := hk _ h₀ (by rw [h.commute,he,map_smul])
  have hl := hz (s-1) (by simp) _ (W.sub_mem h₁ (W.smul_mem (s+1) h₀)) (h.low_spin he)
  have hc := hz s (by simp) _ (W.sub_mem (W.sub_mem h₁ h₀) (W.smul_mem _ hx)) (h.mid_spin he)
  have hh := hz (s+1) (by simp) _ (W.add_mem h₁ (W.smul_mem s h₀)) (h.high_spin he)
  have hn : s*(s+1)*(2*s+1) ≠ 0 := by positivity
  apply (Submodule.smul_mem_iff U hn).mp
  rw [Adjacent.collect J s x]
  exact U.add_mem (U.sub_mem (U.smul_mem _ hl) (U.smul_mem _ hc)) (U.smul_mem _ hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
