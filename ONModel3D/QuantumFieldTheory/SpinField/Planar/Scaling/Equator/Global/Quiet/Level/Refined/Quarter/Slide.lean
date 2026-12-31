module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move two lists of insertions in opposite directions across a
fixed bounded test. The scalar strip on the lower edge is continued
by a third vector orbit. This avoids any assumption of analyticity
on the bounded operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → H →ₗᵢ[ℂ] H} {v w x x' y y' u : H} {A : H →L[ℂ] H} {θ : ℝ}

theorem slide (ht : 0 < θ) (hx : Reach (fun t => U t) x x' θ)
    (hy : Reach (fun t => U t) y' y θ) (hv : Reach (fun t => U t) u v θ)
    (he : ∀ t : ℝ, ⟪U t x', A (U t y')⟫_ℂ = ⟪U (-t) u,w⟫_ℂ) :
    ∀ t : ℝ, ⟪U t x, A (U t y)⟫_ℂ = ⟪U (-t) v,w⟫_ℂ := by
  obtain ⟨F,hF,cF,⟨C,bF⟩,F₀,F₁⟩ := hx
  obtain ⟨G,hG,cG,⟨D,bG⟩,G₀,G₁⟩ := hy
  obtain ⟨K,hK,cK,⟨E,bK⟩,K₀,K₁⟩ := hv
  let p (z : ℂ) := z + θ*I
  let L (z : ℂ) := ⟪F (p (conj z)), A (G z)⟫_ℂ
  let R (z : ℂ) := ⟪K (-conj z), w⟫_ℂ
  let S := {z : ℂ | 0 < z.im ∧ z.im < θ}
  let T := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ θ}
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hp (z : ℂ) : (p (conj z)).im = θ - z.im := by simp [p]; ring
  have hm : MapsTo (fun z => p (conj z)) T T := by
    intro z hz
    change 0 ≤ (p (conj z)).im ∧ (p (conj z)).im ≤ θ
    rw [hp]
    exact ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
  have hq : MapsTo (fun z : ℂ => -conj z) T T := by
    intro z hz
    change 0 ≤ (-conj z).im ∧ (-conj z).im ≤ θ
    simpa using show 0 ≤ z.im ∧ z.im ≤ θ from hz
  have hd : DifferentiableOn ℂ L S := by
    intro z hz
    have hh : p (conj z) ∈ S := by
      change 0 < (p (conj z)).im ∧ (p (conj z)).im < θ
      rw [hp]
      exact ⟨sub_pos.mpr hz.2,sub_lt_self _ hz.1⟩
    have hf : DifferentiableAt ℂ (fun u => F (p u)) (conj z) :=
      (hF.differentiableAt (ho.mem_nhds hh)).comp _ (differentiableAt_id.add_const _)
    have hi : DifferentiableAt ℂ (fun u => innerSL ℂ (F (p (conj u)))) z :=
      hf.comp_semilinear₂ (innerSL ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    exact (hi.clm_apply (A.differentiable.differentiableAt.comp _
      (hG.differentiableAt (ho.mem_nhds hz)))).differentiableWithinAt
  have hd' : DifferentiableOn ℂ R S := by
    intro z hz
    have hh : -conj z ∈ S := by simpa [S] using hz
    have hf : DifferentiableAt ℂ (fun u => K (-u)) (conj z) :=
      (hK.differentiableAt (ho.mem_nhds hh)).comp _ differentiableAt_id.neg
    have hi : DifferentiableAt ℂ (fun u => innerSL ℂ (K (-conj u))) z :=
      hf.comp_semilinear₂ (innerSL ℂ) (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
    exact (hi.clm_apply (differentiableAt_const w)).differentiableWithinAt
  have hc : ContinuousOn L T := (cF.comp (by unfold p; fun_prop) hm).inner
    (A.continuous.comp_continuousOn cG)
  have hc' : ContinuousOn R T := (cK.comp (by fun_prop) hq).inner continuousOn_const
  have hb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖L z‖ ≤ C := by
    refine ⟨C*(‖A‖*D),fun z hz hz' => (norm_inner_le_norm ..).trans ?_⟩
    have hh := hm (show z ∈ T from ⟨hz,hz'⟩)
    exact mul_le_mul (bF _ hh.1 hh.2) ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (bG _ hz hz') (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (bF _ hh.1 hh.2))
  have hb' : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ θ → ‖R z‖ ≤ C := by
    refine ⟨E*‖w‖,fun z hz hz' => (norm_inner_le_norm ..).trans ?_⟩
    have hh := hq (show z ∈ T from ⟨hz,hz'⟩)
    exact mul_le_mul_of_nonneg_right (bK _ hh.1 hh.2) (norm_nonneg _)
  have hh (t : ℝ) : L t = R t := by
    dsimp only [L,p,R]
    rw [conj_ofReal,F₁,G₀,← ofReal_neg,K₀]
    exact he t
  intro t
  have hg := strip_agree ht hd hc hb hd' hc' hb' hh (z := t+θ*I) (by simp [ht.le]) (by simp)
  have ha : p (conj ((t:ℂ)+θ*I)) = t := by simp [p]
  have hk : -conj ((t:ℂ)+θ*I) = ((-t:ℝ):ℂ)+θ*I := by simp; ring
  dsimp only [L,R] at hg
  rwa [ha,F₀,G₁,hk,K₁] at hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
