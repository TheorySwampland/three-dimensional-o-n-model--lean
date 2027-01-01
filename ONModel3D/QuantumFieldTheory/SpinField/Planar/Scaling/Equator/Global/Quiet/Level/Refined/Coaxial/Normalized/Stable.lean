module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Sign
import Mathlib.Tactic.Positivity

/-! The tolerances depend only on the portal bound and the
required radial error, uniformly over all incoming charts. -/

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

theorem stable (hE : 1 ≤ E) (hη : 0 < η) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ δ > (0:ℝ), Quantitative E η ε δ := by
  obtain ⟨ε₀,h₀,hs⟩ := scales hE hη
  refine ⟨ε₀,h₀,fun ε hε => ⟨min 1 ε,lt_min zero_lt_one hε.1,?_⟩⟩
  intro θ a u U b b₁ b₂ C β g X Y P Q t v m n ht _ hw _ ha hu hh hb hd h₁ h₂ hn hv hq
  have ha' : a ∈ Ioc (0:ℝ) 1 :=
    ⟨ha.1,ha.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have he := hε.1
  obtain ⟨k,f,p⟩ := represents hE ha' he (by rw [abs_neg,abs_of_pos ha.1] : |-a| = a)
    hq.1 hv.near_left hv.tilt_left
  obtain ⟨l,f',p'⟩ := represents hE ha' he (abs_of_pos ha.1)
    hq.2 hv.near_right hv.tilt_right
  exact normalize hE ht hw ha' he (hs ε hε).1 (hs ε hε).2 hv p p' hb h₁ h₂ hn hu hh
    (hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))

theorem qualitative (hE : 1 ≤ E) (hη : 0 < η) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀, ∃ δ > (0:ℝ), Stable E η ε δ := by
  obtain ⟨ε₀,h₀,hs⟩ := stable hE hη
  refine ⟨ε₀,h₀,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := hs ε hε
  exact ⟨δ,hδ,h.stable hE⟩

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
