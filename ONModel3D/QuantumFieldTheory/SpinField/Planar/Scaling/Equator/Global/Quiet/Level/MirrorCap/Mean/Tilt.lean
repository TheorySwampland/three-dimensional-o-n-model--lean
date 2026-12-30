module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Tilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The tilted expectation of a bounded spherical density equals
its weighted volume times the derivative of the free energy per unit
volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)
open Sphere (free whole weight_volume)
open Sphere.Probe (Reads whole_square tilted_inner tilted_joint patch_law patch_deriv)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {Q : FieldLaw 2} {Δ c s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (Q.map fun ω => c • ω))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hc : Stress.ConformalLaw (Q.map fun ω => c • ω) Δ)

def tilt (T : ℝ) : Lp ℝ 2 Q.toMeasure := (whole_square hu hm hΔ hz T).toLp _

def pressureSlope (T : ℝ) := deriv (free hu) T * Real.exp (free hu T) / (2*π^2)

theorem tilt_ae (T : ℝ) :
    ⇑(tilt hu hm hΔ hz T) =ᵐ[Q.toMeasure] fun ω => Real.exp (T * whole hu ω) :=
  (whole_square hu hm hΔ hz T).coeFn_toLp

theorem tilt_inner (T : ℝ) (X : Lp ℝ 2 Q.toMeasure) :
    ⟪tilt hu hm hΔ hz T,X⟫_ℝ = ∫ ω, X ω * Real.exp (T * whole hu ω) ∂Q.toMeasure :=
  tilted_inner hu hm hΔ hz T X

include hc

theorem patch_inner (T : ℝ) (hs : 0 < s) (a : P) :
    ⟪tilt hu hm hΔ hz T,patch hu s a⟫_ℝ = capMass s * pressureSlope hu T := by
  have hd := (patch_deriv hu hm hΔ hz hc T hs).deriv
  rw [weight_volume] at hd
  rw [tilt,tilted_joint hu hm hΔ hz,← patch_law hu hΔ hc hz s a,← tilted_joint hu hm hΔ hz,
    tilted_inner hu hm hΔ hz,pressureSlope,hd]
  field_simp [(capMass_pos hs).ne',(Real.exp_pos (free hu T)).ne',Real.pi_pos.ne']

theorem blend_inner {f : P → ℝ} (hf : Mask f) (T : ℝ) (hs : 0 < s) :
    ⟪tilt hu hm hΔ hz T,blend hu f s⟫_ℝ =
      (∫ a, Sphere.weight 3 a * f a) * pressureSlope hu T := by
  rw [hf.inner_blend hu hΔ]
  simp_rw [patch_inner hu hm hΔ hz hc T hs]
  rw [integral_mul_const]
  field_simp [(capMass_pos hs).ne']

theorem blend_mean {f p : P → ℝ} (hf : Mask f) (hp : Below Δ p)
    {X : Lp ℝ 2 Q.toMeasure} (hX : Reads hu p X)
    (he : ∀ x, p x = Sphere.weight (3-Δ) x * f x) (T : ℝ) :
    ⟪tilt hu hm hΔ hz T,X⟫_ℝ =
      (∫ a, Sphere.weight 3 a * f a) * pressureSlope hu T := by
  let s (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hl := hf.blend_limit hu hΔ hp hX he hs tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := tilt hu hm hΔ hz T)).inner (𝕜 := ℝ) hl)
    tendsto_const_nhds (.of_forall fun n => blend_inner hu hm hΔ hz hc hf T (hs n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
