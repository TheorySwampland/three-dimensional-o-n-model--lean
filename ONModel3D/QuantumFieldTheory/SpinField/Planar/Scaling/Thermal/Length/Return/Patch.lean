module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Patch.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Geometry

/-! Uniform positive background on three independent inner boxes in a
mass window. Choose the common shrinkage, volume fraction and both
comparison constants before choosing the temperature and the two scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter NonGaussian
open Collision (State)
open Collision.Fusion (Slope A B)
open Collision.Fusion.Estimate (far)
open Collision.Fusion.Estimate.Triple (Remote remote)

/-- The charge record propagates from the outer radius to every
displacement between the far mark and a point in the inner boxes. -/
theorem Patch.charge_lower_at (ρ : Slope) {C : ℝ} (hC : 1 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ {ν : State}, Active ν → ∀ j : ℕ, 1 ≤ j →
      Charge.Regular (B ν) (-ρ.val) C (2^j) →
      ∀ y, Remote j y → b * B ν (2^j)^2 ≤ Charge.kernel ν (far (2^j)-y) := by
  obtain ⟨b,hb,h⟩ := Patch.amplitude_multiple ρ.val hC 24
  refine ⟨b^2, by positivity, ?_⟩
  intro ν hν j hj hr y hy
  have hy' : far (2^j) - y ∈ box (8 * 2^j) := by
    rw [Critical.mem_box_norm, ← dist_eq_norm, Nat.cast_mul, Nat.cast_pow, Nat.cast_two,
      Nat.cast_ofNat]
    exact hy.2
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_pos hb (hν.amplitude_pos _)).le (h hν j hj hr) 2).trans ?_
  rw [Qualification.amplitude, Real.sq_sqrt
    (show 0 ≤ Charge.axial ν (24 * 2^j) from (hν.kernel_pos _).le)]
  exact hν.kernel_order.axis_le ((Charge.Cube.l1_le hy').trans (by omega))

/-- Positive background for the two-scale bound, retaining the actual
four-point term in the error at the temperature of the current pair. -/
theorem patch (D : ℝ) (ρ : Slope) : Patch D ρ := by
  intro C hC
  obtain ⟨K,hK,ho⟩ := Triple.outer_at D ρ C hC
  have hc := zero_lt_one.trans_le hC
  have hk := zero_lt_one.trans_le hK
  have hf := NearLeg.factor_pos
  obtain ⟨d,hd,hg⟩ := Patch.gain_at ρ hC
    (show 0 < K^2 * (3 * NearLeg.factor + 1) by positivity)
  obtain ⟨δ,hδ,hw⟩ := Collision.Fusion.Estimate.Patch.boxes d hd
  obtain ⟨b,hb,hl⟩ := Patch.charge_lower_at ρ hC
  let Z := K^2 * ((2:ℝ)^d)^ρ.val * C
  refine ⟨δ, b/4, Z/4, hδ, by positivity, by unfold Z; positivity, ?_⟩
  filter_upwards [ho, eventually_ge_atTop d] with i hi hi' β j h
  have hν := Active.band β
  have hij : i+2 ≤ j := by have := h.separated; omega
  obtain ⟨U,V,Y,hU,hV,hY,hsets⟩ := hw i hi'
  refine ⟨U,V,Y,hU,hV,hY,fun u hu v hv => ?_⟩
  obtain ⟨ha,huv,hy⟩ := hsets u hu v hv
  refine ⟨ha,fun y hym => ?_⟩
  have hfar := remote hij (Critical.Cut.box_subset
    (show 2^i ≤ 5*2^i/2 by omega) (ha.near hym))
  have hout := hi β j h
  obtain ⟨hyv,hvy⟩ := hy y hym
  have h₁ := Patch.background_at ρ hν hK hout (remote hij ha.left) hfar huv
    (hg hν i hi' h.records.inner _ hyv)
  have h₂ := Patch.error_at ρ hν hK hout h.records hij hi' hfar hvy
  have h₃ := hl hν j (by omega) h.records.charge y hfar
  have hs := Patch.exchange hν (hν.A_pos (by positivity)).le h₃ h₁ h₂
  unfold Z
  convert hs using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
