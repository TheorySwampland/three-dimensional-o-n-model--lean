module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Prior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A comparison for two posterior wall laws. The two continuous
versions of the forecast need only agree almost everywhere. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory
open Ramp.Budget.Trial.Substitute

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {T : ℝ} {m m' : Z → ℝ}

theorem prior_bound (p q : Prior ρ) (hm : Continuous m) (ht : 0 < T) (n : ℕ) :
    ((∫ z, p.d z * m z ∂ρ) - ∫ z, q.d z * m z ∂ρ)^2 ≤
      4*T * divergence ρ p.d q.d + 2/T^n *
        ((∫ z, m z^(2*(n+1)) * p.d z ∂ρ) + ∫ z, m z^(2*(n+1)) * q.d z ∂ρ) := by
  let d := (∫ z, p.d z * m z ∂ρ) - ∫ z, q.d z * m z ∂ρ
  let V := fun z => m z^(2*(n+1))
  have hi {u : Z → ℝ} (hu : Continuous u) : Integrable u ρ :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL := (hi (p.cont.mul hm)).sub (hi (q.cont.mul hm))
  have hR := ((hi p.cont).add (hi q.cont)).const_mul (d^2)
  have hD := (hi (continuous_delta p.cont q.cont p.pos q.pos)).const_mul (8*T)
  have hv : Continuous V := hm.pow _
  have hM := (hi (hv.mul p.cont)).add (hi (hv.mul q.cont))
  have h := integral_mono (hL.const_mul (4*d)) ((hR.add hD).add (hM.const_mul (4/T^n)))
    (fun z => discrepancy (p.pos z) (q.pos z) ht n (m z) d)
  rw [integral_const_mul,integral_sub' (hi (p.cont.mul hm)) (hi (q.cont.mul hm)),
    integral_add' (hR.add hD) (hM.const_mul _),integral_add' hR hD,
    integral_const_mul,integral_add' (hi p.cont) (hi q.cont),p.mass,q.mass,
    integral_const_mul,integral_const_mul,integral_add' (hi (hv.mul p.cont)) (hi (hv.mul q.cont))] at h
  unfold divergence
  unfold d V at h
  simp only [div_eq_mul_inv,Pi.mul_apply] at h ⊢
  linarith only [h]

theorem prior_ae (p q : Prior ρ) (hm : Continuous m) (he : m' =ᵐ[ρ] m)
    (ht : 0 < T) (n : ℕ) :
    ((∫ z, p.d z * m' z ∂ρ) - ∫ z, q.d z * m z ∂ρ)^2 ≤
      4*T * divergence ρ p.d q.d + 2/T^n *
        ((∫ z, m' z^(2*(n+1)) * p.d z ∂ρ) + ∫ z, m z^(2*(n+1)) * q.d z ∂ρ) := by
  have h : (fun z => p.d z * m' z) =ᵐ[ρ] (fun z => p.d z * m z) :=
    he.mono fun z hz => congrArg (_ * ·) hz
  have h' : (fun z => m' z^(2*(n+1)) * p.d z) =ᵐ[ρ] (fun z => m z^(2*(n+1)) * p.d z) :=
    he.mono fun z hz => by dsimp; rw [hz]
  rw [integral_congr_ae h,integral_congr_ae h']
  exact prior_bound p q hm ht n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
