module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Combine
import Mathlib.Tactic.Positivity

/-! Bound the extra height term, allowing a negative affine
coefficient at the missing support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

variable {α γ : ℝ}
variable {f f' : Space → ℝ → ℝ}

theorem normalize (hE : 1 ≤ E) (ht : θ ∈ belt) (hw : Wide θ g)
    (ha : a ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hε : 16000*E^2*ε ≤ 1/(2*E))
    (hη : fee E * ε ≤ η) (hv : View E θ a ε g b₁ b₂ P Q t v m n)
    (p : Represents E θ a ε b₁ g Q k f) (p' : Represents E θ a ε b₂ g Q l f')
    (hb : 0 < b) (h₁ : Allowed b b₁) (h₂ : Allowed b b₂) (hn : b₁ ≠ b₂)
    (hu : 0 ≤ U) (hh : U ≤ u) (hd : b*u ≤ ε*a^2) : Quantified E θ a η b U g Q := by
  intro c hc h h'
  obtain ⟨α,γ,w⟩ := blend hb h₁ h₂ hn hc
  have hD := denom_tight hE w p.rate p'.rate
  have hL (r : ℝ) (hr : r ∈ widths) : 1/(2*E) ≤ denom α γ k l r :=
    denom_lower hE w hε (p'.lower r hr) (p.close hE ht hw ha he p' hr)
  have hm : 0 ≤ h ∧ h ≤ u := by
    rcases h' with rfl | rfl
    · exact ⟨le_rfl,hu.trans hh⟩
    exact ⟨hu,hh⟩
  refine ⟨fun r x => (denom α γ k l r)⁻¹*numerator θ α γ c h Q k l f f' x r,
    fun x hx => ?_,denom α γ k l,fun r hr => ⟨denom_range hE hD hr (hL r hr),?_⟩⟩
  · exact corrected hE ha.1 hη hD hL (numerator_tight hE ht hv ha.1 he w p.rate p'.rate
      (p.small x) (p'.small x) (offset_bound ha.1 he hb hc hm.1 hm.2 hd x) hx)
  have := zero_lt_one.trans_le hE
  exact combine p p' w hr (lt_of_lt_of_le (by positivity) (hL r hr)).ne' h

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
