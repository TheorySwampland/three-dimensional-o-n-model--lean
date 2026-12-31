module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two bare magnetic readings in the reference quotient
are priced at a fixed multiple of their separation. Division by
their exact correlation leaves a bounded initial price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Frame (traceWord)
open Selection.Observation.Estimate.Single (spin)
open Selection.Observation.Estimate.Contact (moment_pair)
open Equator.Quiet.Profile.Count (estimate mem_annulus)
open Window.Ramp.Budget.Plan.Scale (leg leg_sq)
open Threshold (axial axial_pos)
open Thermal.Exclusion.Wall.Prediction (pin)

def site (w : ℕ) : Site := Pi.single 0 (w:ℤ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {w : ℕ}

theorem site_norm (w : ℕ) : ‖site w‖ = w := by
  rw [site, Pi.norm_single, Int.norm_natCast]

theorem trace_integral (hν : IsFreeBoundaryState betaChi ν) (w : ℕ) :
    (∫ σ, traceWord (site w) σ ∂ν.toMeasure) = axial ν w / 2 := by
  have hp := moment_pair hν ![0, site w]
  simpa only [Selection.Observation.Estimate.Contact.pair, Critical.spinMoment, axial, site,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, traceWord, Pi.mul_apply,
    spin, shift, Function.comp_apply, QFTInfra.LatticeMaximalCorrelation.translate, add_zero, sub_zero] using! hp

theorem trace_bounded (x : Site) : IsBoundedObservable (traceWord x) :=
  (coordinate_bounded 0 0).mul ((coordinate_bounded 0 0).translate x)

theorem trace_support (w : ℕ) :
    DependsOn (traceWord (site w)) (box (64*w) : Set Site) := by
  intro σ τ h
  have hx : site w ∈ box (64*w) := mem_box_norm.mpr (by rw [site_norm]; exact_mod_cast
    (show w ≤ 64*w by omega))
  change (σ 0).val 0 * (σ (site w + 0)).val 0 =
    (τ 0).val 0 * (τ (site w + 0)).val 0
  rw [add_zero, h 0 (Displacement.origin_mem _), h (site w) hx]

theorem trace_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B > (0:ℝ), ∀ w : ℕ, 64 ≤ w →
      prediction (traceWord (site w)) (64*w) ≤ B * (axial ν w / 2) := by
  obtain ⟨η, hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨_, D, _, hD, hd⟩ := hg.powers
  obtain ⟨E⟩ := estimate hν
  obtain ⟨C, hC, hc⟩ := pin Current.bounded_twist
  have hE := E.positive
  let p := 3/2 - η
  refine ⟨2 * C^2 * E.B^2 * D * (128:ℝ)^p, by positivity, ?_⟩
  intro w hw
  let r := w/64
  have hr : 1 ≤ r := by unfold r; omega
  have hw' : w ≤ 128*r := by unfold r; omega
  have hx : site w ∈ Equator.Quiet.Profile.Count.annulus r := by
    rw [mem_annulus, mem_box_norm, site_norm]
    constructor
    · exact_mod_cast (show w ≤ 2048*r by omega)
    exact_mod_cast (show 20*r < w by unfold r; omega)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hu : (w:ℝ)/r ≤ 128 := by
    rw [div_le_iff₀ hr']
    exact_mod_cast hw'
  have hm := (hd r w hr (Nat.div_le_self ..)).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hu (by linarith only [hg.small])) hD.le)
        (axial_pos hν w).le)
  have hb : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have hs : DependsOn (spin 0) (box r : Set Site) :=
    fun _ _ he => by simp only [spin, he 0 (Displacement.origin_mem _)]
  have hp := Flux.two_price hC hc hr (by unfold r; omega : 4096*r ≤ 64*w) hx hb hb hs hs
  rw [traceWord, mul_comm]
  refine hp.trans ?_
  rw [← sq]
  have he := pow_le_pow_left₀ (prediction_nonneg ..) (E.predict r hr 0) 2
  rw [mul_pow, leg_sq hν] at he
  exact (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))
    (sq_nonneg C)).trans_eq (by unfold p; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
