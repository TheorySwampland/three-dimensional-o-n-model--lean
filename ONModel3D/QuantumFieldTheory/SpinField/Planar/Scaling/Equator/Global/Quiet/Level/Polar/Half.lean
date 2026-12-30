module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.State
import Mathlib.Tactic.Ring

/-! Relative entropy of the hemisphere source. Rotation invariance
identifies the energy term in the perturbation formula with the
derivative of the full spherical pressure. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Recovery.Plane (space vacuum project mirror_preserving)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Dyson (sweep)
open Sphere (free state half half_laplace prepared whole wholeLp whole_ae)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

include hr hΔ in
theorem charge_deriv (hm : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    {x D : Lp ℝ 2 Q.toMeasure} (hs : sweep ht x = half hu) (T : ℝ)
    (hD : ⇑D =ᵐ[Q.toMeasure] fun w => exp (doubled hm (T • half hu) w)) :
    deriv (free hu) T = 2 * π * ⟪x,D⟫_ℝ / exp (free hu T) := by
  have hD' : ⇑D =ᵐ[Q.toMeasure] fun w => exp (T * whole hu w) := by
    filter_upwards [hD,doubled_ae hm (half hu),Lp.coeFn_smul T (doubled hm (half hu))] with w hw h₁ h₂
    rw [hw,doubled_smul,h₂,Pi.smul_apply,smul_eq_mul,h₁,whole]
  rw [(Sphere.free_deriv hu hr hΔ hm T).deriv,← circle_pair hu hm hΔ ht hs hD',L2.inner_def]
  refine congrArg (· / _) (integral_congr_ae ?_)
  filter_upwards [whole_ae hu hm,hD'] with w hw he
  rw [Real.inner_apply,hw,he]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {j : space Q →ₗᵢ[ℂ] H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΩ : j (vacuum Q) = Ω) (hangle : AngleReach j (standard h h') ht)

include hν hS ha hl hn hΩ hangle

theorem relative_half {x : Lp ℝ 2 Q.toMeasure} {Z : ℕ → Lp ℝ 2 Q.toMeasure} {σ : ℝ}
    (hZ : ∀ n, RayAction M j (Z n)) (hσ : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hx : Tendsto Z atTop (𝓝 x))
    (hs : sweep ht x = half hu) (T : ℝ) :
    let ξ := j (state hu hr hΔ T)
    IntegrableOn (integrand (score M (expect ξ) (expect Ω))) (Ioi 0) ∧
      relative M (expect ξ) (expect Ω) = T * deriv (free hu) T - free hu T := by
  have h₁ : ⇑(T • half hu : Lp ℝ 2 Q.toMeasure) =ᵐ[Q.toMeasure]
      fun w => T * half hu w := Lp.coeFn_smul T (half hu)
  have he : MemLp (fun w => exp ((T • half hu : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure :=
    (half_laplace hu hr hΔ T).ae_eq (h₁.fun_comp exp).symm
  have hp : expVector he = prepared hu hr hΔ T := by
    rw [expVector,prepared]
    refine congrArg (project Q) (Lp.ext ?_)
    filter_upwards [lift_ae he,Sphere.wave_ae hu hr hΔ T,h₁] with w hw hw' hw''
    rw [hw,hw',hw'']
  have hnorm : ‖j (expVector he)‖ = exp (free hu T / 2) := by
    rw [j.norm_map,hp,Sphere.norm_prepared hu hr hΔ hν hS ha hl hn T]
  have hz : j (expVector he) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact (exp_pos _).ne')
  have hζ : NormedSpace.normalize (j (expVector he)) = j (state hu hr hΔ T) := by
    rw [NormedSpace.normalize,hnorm,hp,state,map_smul,Complex.coe_smul,neg_div,exp_neg]
  obtain ⟨D,hD,hi,hrel⟩ :=
    relative_ray hν hS ha hl hn hΩ hangle hZ hσ hb hx hs T he hz
  have hd := charge_deriv hu hr hΔ (mirror_preserving hν hS hl) hs T hD
  rw [hζ] at hrel hi
  refine ⟨hi,hrel.trans ?_⟩
  rw [hnorm,log_exp,sq,← exp_add,add_halves,hd,real_inner_smul_left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
