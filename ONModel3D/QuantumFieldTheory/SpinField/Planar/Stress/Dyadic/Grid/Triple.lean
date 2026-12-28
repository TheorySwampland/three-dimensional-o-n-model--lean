module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Sample

/-! # Control of the third ordered signal in terms of the three local speeds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Matrix

variable {X Y Z : Motion} {x : Point 2} {k R S T : ℝ}

theorem speed_locate (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) :
    speed k 0 (locate x X) y = speed k x X y := by
  simp only [speed_eq, locate, velocity, map_zero, LinearMap.zero_apply, add_zero]

theorem orderedProfile_locate (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (Y Z : Motion) :
    orderedProfile W k g x Y Z = orderedProfile W k g 0 (locate x Y) (locate x Z) := by
  funext y
  simp only [orderedProfile, speed_locate]
  rfl

theorem speed_origin (k : ℝ) (a : ℝ) (X : Motion) (y : Point 2) :
    speed k 0 (a • X) y = a • speed k 0 X y := by
  simp only [speed_eq, velocity, Prod.smul_fst, Prod.smul_snd, map_zero, LinearMap.zero_apply,
    add_zero, map_smul, smul_neg, smul_add, smul_zero]
  rw [smul_comm k a]

theorem orderedProfile_smul (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (Y Z : Motion) (a b : ℝ) :
    orderedProfile W k g 0 (a • Y) (b • Z) = (a * b) • orderedProfile W k g 0 Y Z := by
  funext y
  simp only [orderedProfile, speed_origin, map_smul, Prod.smul_snd, Pi.smul_apply,
    LinearMap.smul_apply, smul_apply, ← smul_neg, smul_eq_mul]
  ring

def thirdPrice (W : Grid.Window) (k : ℝ) := (exists_local_bound W k).choose * (k + 2)

theorem thirdPrice_pos (W : Grid.Window) (hk : 0 ≤ k) : 0 < thirdPrice W k :=
  mul_pos (exists_local_bound W k).choose_spec.1 (by positivity)

theorem SpeedBound.normalized (hX : SpeedBound x X R) (hR : 0 < R) :
    ‖R⁻¹ • locate x X‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, inv_mul_le_iff₀ hR, mul_one]
  exact max_le hX.1 hX.2

theorem thirdProfile_bound (W : Grid.Window) (hk : 0 ≤ k) (g : SpinGroup 3)
    (hX : SpeedBound x X R) (hY : SpeedBound x Y S) (hZ : SpeedBound x Z T)
    (hS : 0 < S) (hT : 0 < T) (y : Point 2) :
    |thirdProfile W k g x X Y Z y| ≤ thirdPrice W k * R * S * T := by
  have hR := hX.nonneg
  have hP := thirdPrice_pos W hk
  by_cases hy : thirdProfile W k g x X Y Z y = 0
  · rw [hy, abs_zero]
    positivity
  let V := S⁻¹ • locate x Y
  let U := T⁻¹ • locate x Z
  have hv := thirdProfile_support hy
  have h := (exists_local_bound W k).choose_spec.2 g V U y
    (hY.normalized hS) (hZ.normalized hT) hv
  have he : orderedProfile W k g x Y Z = (S * T) • orderedProfile W k g 0 V U := by
    rw [orderedProfile_locate, ← orderedProfile_smul, show S • V = locate x Y from
      smul_inv_smul₀ hS.ne' _, show T • U = locate x Z from smul_inv_smul₀ hT.ne' _]
  rw [thirdProfile, he, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos (mul_pos hS hT), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (apply_bound h (speed_bound hk hX hv))
    (mul_pos hS hT).le).trans_eq (by unfold thirdPrice; ring)

theorem controlled_third_div {ν μ : Grid.Law} {r : ℕ} {ℓ u : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ) (hu : u ≤ 2) (hμ : Grid.Input ν r μ)
    (W : Grid.Window) (g : SpinGroup 3)
    (hX : SpeedBound x X R) (hY : SpeedBound x Y S) (hZ : SpeedBound x Z T)
    (hR : 0 < R) (hS : 0 < S) (hT : 0 < T) (z : Point 2) (i : Fin 2) :
    let C := sampleVariance k (thirdPrice W k)
    Posterior.Controlled μ (Signal.rate C) (max 2 C)
      (fun σ => sample ν r k ℓ u z i (thirdFunction W k g x X Y Z) σ / (R * S * T)) := by
  have hk' : 0 ≤ k := by linarith
  refine controlled_sample_div (f := thirdFunction W k g x X Y Z) hν hk hℓ hu hμ
    (fun _ h => thirdProfile_support h) (thirdPrice_pos W hk').le (by positivity) ?_ z i
  exact fun y => (thirdProfile_bound W hk' g hX hY hZ hS hT y).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
