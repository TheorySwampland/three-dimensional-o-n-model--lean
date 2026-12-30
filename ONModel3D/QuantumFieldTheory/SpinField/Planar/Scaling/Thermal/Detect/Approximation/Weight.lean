module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Axis
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The smeared field of a compact test in the unit axial normalization is a
sum of weighted spins in a cube, and the weights are bounded in the
normalization of the polynomials on this cube. The constant holds for all
rows with a large correlation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Critical Critical.Interaction Filter MeasureTheory NonGaussian StatisticalMechanics
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical.Drop (axial)
open Length (Band)
open QFTInfra.Foundation
open Reheat (Growth)
open Planar.Recovery (location)
open Planar.Recovery.Block (Inside)
open Infrared.Moving (Cylinder)
open Fold (scale)
open Displacement.Approximation (Values)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {η c C : ℝ} {D : Set (Point 2)}

/-- The coefficient of one spin component in the smeared field. -/
def weight (z : ℝ) (r : ℕ) (f : SpinTest 2) (k : Fin 2) (x : Site) : ℝ :=
  z * ((r:ℝ)⁻¹)^3 * f (fun i => (r:ℝ)⁻¹ * (x i : ℝ)) k

theorem outside_zero {f : SpinTest 2} (hf : Inside D f) (hD : D ⊆ {x | ‖x‖ < 10}) {r : ℕ}
    (hr : 0 < r) {x : Site} (hx : x ∉ box (3*(4*r))) :
    f (fun i => (r:ℝ)⁻¹ * (x i : ℝ)) = 0 := by
  by_contra h
  have hn : ‖(fun i => (r:ℝ)⁻¹ * (x i : ℝ) : Point 2)‖ < 10 :=
    hD (hf.2 (subset_tsupport _ h))
  apply hx
  rw [Pressure.box_mem_iff]
  intro i
  have hi := (norm_le_pi_norm (fun i => (r:ℝ)⁻¹ * (x i : ℝ) : Point 2) i).trans_lt hn
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr'),inv_mul_lt_iff₀ hr'] at hi
  have h₁ : |x i| ≤ (3*(4*r) : ℕ) := by
    have : (|x i| : ℝ) ≤ ((3*(4*r) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact abs_le.mp h₁

theorem field_eq (hS : IsRawField S) {f : SpinTest 2} (hf : Inside D f)
    (hD : D ⊆ {x | ‖x‖ < 10}) {r : ℕ} (hr : 0 < r) (z : Spacing) (σ : SpinConfiguration 2) :
    (z.val • S (spacing r hr) σ) f =
      ∑ k : Fin 2, Signal.field (box (3*(4*r))) (weight z.val r f k) k σ := by
  have h := (hS (spacing r hr)).2 σ f
  have he := h.unique (hasSum_sum_of_ne_finset_zero (s := box (3*(4*r))) fun x hx => by
    change _ * ⟪f (fun i => (r:ℝ)⁻¹ * (x i : ℝ)),_⟫_ℝ = 0
    rw [outside_zero hf hD hr hx,inner_zero_left,mul_zero])
  change z.val * S (spacing r hr) σ f = _
  rw [he,Finset.mul_sum]
  simp only [Signal.field]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change z.val * (((r:ℝ)⁻¹)^3 * 1 * ⟪f (fun i => (r:ℝ)⁻¹ * (x i : ℝ)),(σ x).val⟫_ℝ) = _
  simp only [PiLp.inner_apply,Finset.mul_sum,weight,RCLike.inner_apply,conj_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem unit_bound (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ b : Band, (24*r : ℕ) * m b ≤ 1 →
      (unit b r).val * ((r:ℝ)⁻¹)^3 ≤ B / scale (XY.freeState b) (3*(4*r)) := by
  obtain ⟨n,d,_,hd,hden⟩ := hg.density hη hc
  refine ⟨Real.sqrt (12^3*24^3/d),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with r hn hr b hm
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let ν := XY.freeState b
  have h := hden b b.property (24*r) (by omega) hm
  have hA := (free_regular (Length.in_band b.property)).axial_antitone (show r ≤ 24*r by omega)
  have hu := unit_sq b r
  have hB : 0 < boxSum ν (24*r) := (Row.of_band b).boxSum_pos _
  have hs : 0 < scale ν (3*(4*r)) := by
    unfold scale
    rw [show 2*(3*(4*r)) = 24*r by ring]
    positivity
  rw [le_div_iff₀ hs]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow,mul_pow,scale,show 2*(3*(4*r)) = 24*r by ring,Real.sq_sqrt (by positivity),
    le_div_iff₀ hd]
  have h₂ : d * boxSum ν (24*r) ≤ (24*(r:ℝ))^3 * axial ν r := by
    have h' := h.trans hA
    unfold NonGaussian.Threshold.boxDensity at h'
    rw [mul_div_assoc',div_le_iff₀ (by positivity)] at h'
    push_cast at h'
    linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 12^3 * ((unit b r).val^2 * ((r:ℝ)⁻¹)^3) by
    positivity)
  calc
    _ = 12^3 * ((unit b r).val^2 * ((r:ℝ)⁻¹)^3) * (d * boxSum ν (24*r)) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := h₃
    _ = 12^3 * 24^3 * ((unit b r).val^2 * axial ν r) := by
      field_simp
    _ = _ := by rw [hu,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
