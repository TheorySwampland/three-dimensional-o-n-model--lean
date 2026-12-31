module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Conjugate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The first spatial moment of the jump implements dilation.
We differentiate the conjugated charge, without differentiating
the boundary current pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open WallFilter.Plane (Annular opposite)
open scoped Topology InnerProductSpace ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H}
    {G : Ground H} {V : Motion H} {l : Flow (Motion H)}
    {A : H →L[ℂ] H} {z : H} {r b q : ℝ}
    {net : Set ℂ → VonNeumannAlgebra H} {B : ℝ → VonNeumannAlgebra H}

local notation "U₀" => time R
local notation "Ω₀" => G.vacuum

theorem scale (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock U₀ p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    (hd : g.Conserved hR hT) (hg : g.Local net) (hreal : g.Real)
    (hO : Regions R net Ω₀ (fun r => G.net.alg (near r)) B)
    (h : WallFilter.Plane.Region G U₀ V l)
    (hr : 0 < r) (hq : r ≤ q) (hA : Annular G U₀ V l r b A) (hz : z ∈ orbit U₀)
    (he : Scale.mass q (current g z A Ω₀) =ᶠ[𝓝 (0:ℝ)]
      fun t => ⟪z,U₀ t (energy (opposite U₀ V) (U₀ (-t) (A Ω₀)))⟫_ℂ) :
    (∫ y : ℂ, plateAt q y • (y.re • jump g z A Ω₀ 1 y + y.im • jump g z A Ω₀ 2 y)) =
      Complex.I * ⟪z,deriv (fun t => l t (A Ω₀)) 0⟫_ℂ := by
  let P (t : ℝ) := ⟪z,U₀ t (energy (opposite U₀ V) (U₀ (-t) (A Ω₀)))⟫_ℂ
  have hp : ContDiff ℝ 1 P := by
    have hpoly (t : ℝ) := hA.conjugate_energy h (-t)
    simp only [neg_neg] at hpoly
    unfold P
    simp only [hpoly,inner_add_right,← Complex.coe_smul,inner_smul_right]
    have h₁ : ContDiff ℝ 1 (fun t : ℝ => ((-t:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_id.neg
    have h₂ : ContDiff ℝ 1 (fun t : ℝ => (((-t)^2:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.pow 2)
    exact (contDiff_const.add ((contDiff_const.mul h₁).mul contDiff_const)).add
      (h₂.mul contDiff_const)
  have hΩ : Ω₀ ∈ orbit U₀ := by
    rw [mem_orbit,funext h.fixed]
    exact contDiff_const
  have ha := hA.direct h
  have hi := Scale.moment_at_zero (hr.trans_le hq)
    (far g hR hT hc hsym hg hreal hO hz hΩ ha hr hq)
    (continuous_current g hR hT hc hsym hz hΩ ha)
    (conserved g hR hT hc hsym hd hz hΩ ha) hp he
  have hn := (hA.derivative_energy h).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)
  simp only [Function.comp_def,Pi.neg_apply,neg_neg,neg_one_smul] at hn
  have hd' := (hasDerivAt_const (0:ℝ) z).inner ℂ hn
  rw [inner_zero_left,add_zero,inner_neg_right,inner_smul_right] at hd'
  change (2:ℝ) • Scale.moment q (current g z A Ω₀) 0 = deriv P 0 at hi
  rw [show deriv P 0 = _ from hd'.deriv,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_ofNat] at hi
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  exact hi.trans (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
