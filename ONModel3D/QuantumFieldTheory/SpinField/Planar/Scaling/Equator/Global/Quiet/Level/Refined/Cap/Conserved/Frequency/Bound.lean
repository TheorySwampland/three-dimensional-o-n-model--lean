module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Frequency.Peak
import Mathlib.Tactic.Linarith

/-! Eliminate all frequencies above a bound by restricting the self-adjoint Casimir to the real eigenspace of the squared generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Frequency

open StressTensor.Unitarity
open Ward.Spin (Stable casimir casimir_apply sector mem_sector maximum symmetric)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {t s : ℝ} {x y : E}

theorem TopPair.square (h : TopPair A s x y) : A.X (A.X x) = -(s^2) • x := by
  rw [h.left,map_smul,h.right,smul_neg,smul_smul,sq,neg_smul]

variable [FiniteDimensional ℝ E]

theorem below
    (h : ∀ t : ℝ, s ≤ t → ∀ u : E, A.C u = (t*(t+1)) • u → u = 0)
    (he : A.X (A.X x) = -(s^2) • x) : x = 0 := by
  let W := Module.End.eigenspace (A.X.comp A.X) (-(s^2))
  have hW (u : E) : u ∈ W ↔ A.X (A.X u) = -(s^2) • u := Module.End.mem_eigenspace_iff
  have hm (u : E) (hu : u ∈ W) : casimir A u ∈ W := by
    rw [hW,casimir_apply,← casimir_X,← casimir_X,(hW u).mp hu,
      ← casimir_apply,map_smul,casimir_apply]
  have ht := (symmetric A).restrict_invariant hm
  have hw : Subsingleton W := by
    apply ht.subsingleton_of_no_eigenvalue_finiteDimensional
    intro β
    refine eq_bot_iff.mpr fun u hu => ?_
    change u = 0
    have hβ : A.C u.val = β • u.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)
    by_contra hn
    have hn' : u.val ≠ 0 := fun hz => hn (Subtype.ext hz)
    obtain ⟨v,_,_,hf,hg⟩ := maximum A ((mem_sector A).mpr hβ) hn'
    have hs' : s ≤ ‖A.X v‖ := by
      have h₁ := hg u.val ((mem_sector A).mpr hβ)
      have h₂ := hg _ (Ward.Spin.sector_X A ((mem_sector A).mpr hβ))
      rw [(hW _).mp u.property,norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)] at h₂
      have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      rw [← mul_assoc,← sq] at h₃
      have h₄ := le_of_mul_le_mul_right h₃ (norm_pos_iff.mpr hn')
      exact le_of_sq_le_sq h₄ (norm_nonneg _)
    exact hn' (h _ hs' _ (hf ▸ hβ))
  exact congrArg Subtype.val (hw.elim (⟨x,(hW x).mpr he⟩ : W) 0)

theorem inside {W : Submodule ℝ E} (hw : Stable A W)
    (h : ∀ t : ℝ, s ≤ t → ∀ u ∈ W, A.C u = (t*(t+1)) • u → u = 0)
    (hx : x ∈ W) (he : A.X (A.X x) = -(s^2) • x) : x = 0 := by
  have ht (t : ℝ) (ht : s ≤ t) (u : W)
      (hu : (restrict A hw).C u = (t*(t+1)) • u) : u = 0 :=
    Subtype.ext (h _ ht _ u.property (congrArg Subtype.val hu))
  exact congrArg Subtype.val (below (restrict A hw) (x := ⟨x,hx⟩) ht (Subtype.ext he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Frequency
end
