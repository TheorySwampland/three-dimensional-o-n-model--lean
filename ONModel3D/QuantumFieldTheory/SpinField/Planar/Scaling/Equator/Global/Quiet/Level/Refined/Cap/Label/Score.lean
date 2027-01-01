module
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integrating the variational estimate gives an upper bound by the binary entropy of the two squared amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label


open Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Corner.Linear (cost FiniteAt)
open Corner.Mix (Admissible Together reading label share twice copy pair pair_sq)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w Ω : H} {p q a b s t : ℝ}

variable [CompleteSpace H] {M : VonNeumannAlgebra H}

theorem bound (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ⟪x,y⟫_ℂ = 0)
    (hz : ‖z‖ = 1) (h : z = (a:ℂ) • x + (b:ℂ) • y)
    (ha : 0 < a^2) (hb : 0 < b^2) (hs : a^2 + b^2 = 1)
    (hh : ∀ A ∈ M, ‖star A Ω‖^2 = a^2*‖star A x‖^2 + b^2*‖star A y‖^2)
    (hi : FiniteAt M z Ω) :
    cost M z Ω ≤ a^2*(-log (a^2)) + b^2*(-log (b^2)) := by
  have ht := ((Kosaki.integrableOn_sub ha).const_mul (a^2)).add
    ((Kosaki.integrableOn_sub hb).const_mul (b^2))
  refine (setIntegral_mono_on hi ht measurableSet_Ioi (fun t h₀ => ?_)).trans_eq ?_
  · change 0 < t at h₀
    rw [integrand,sub_le_iff_le_add]
    refine ciSup_le fun A => ?_
    rw [Level.Relative.score_term]
    refine (estimate hx hy he hz h A.val h₀ (hh A.val A.property)).trans_eq ?_
    simp only [Pi.add_apply]
    linarith only [congrArg (fun r : ℝ => r*(1/(1+t))) hs]
  simp only [Pi.add_apply]
  rw [integral_add ((Kosaki.integrableOn_sub ha).const_mul (a^2))
    ((Kosaki.integrableOn_sub hb).const_mul (b^2)),integral_const_mul,
    integral_const_mul,Kosaki.integral_sub ha,Kosaki.integral_sub hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
