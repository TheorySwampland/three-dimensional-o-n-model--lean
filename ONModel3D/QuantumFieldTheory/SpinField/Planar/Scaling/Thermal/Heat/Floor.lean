module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Configuration

/-! The denominator condition used along the contraction paths.
The separation power may be chosen after the derivative order. A
single small power works for all intermediate positions of the table. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open Critical.Interaction (radius)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
  {η δ R t : ℝ} {ℓ : ℕ → ℕ} {P Q : FieldLaw 2}

private theorem charge_floor {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ a > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ b ∈ Set.Ioc (0:ℝ) a, ∀ u : ℝ,
      c * (s ^ (-b)) ^ K ≤ u → 1 ≤ s ^ δ * u ^ 2 := by
  let a := δ / (4*(K+1))
  have ha : 0 < a := by unfold a; positivity
  have he : a * (4*(K+1)) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop ((c^2)⁻¹)] with s hs ht b hb u hu
  have hp := zero_lt_one.trans_le hs
  have hle : δ/2 ≤ δ + -b*K*2 := by
    linarith only [he,ha,mul_le_mul_of_nonneg_right hb.2 hK]
  calc
    _ ≤ c ^ 2 * s ^ (δ/2) := by
      simpa only [mul_inv_cancel₀ (sq_pos_of_pos hc).ne'] using
        (mul_le_mul_of_nonneg_left ht (sq_nonneg c))
    _ ≤ c ^ 2 * s ^ (δ + -b*K*2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hle) (sq_nonneg _)
    _ = s ^ δ * (c * (s ^ (-b)) ^ K) ^ 2 := by
      rw [Real.rpow_add hp, Real.rpow_mul hp.le (-b*K), Real.rpow_mul hp.le (-b), Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)

theorem denominator (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hR : 0 < R) (n : ℕ) (hδ : 0 < δ) :
    ∃ a > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ b ∈ Set.Ioc (0:ℝ) a, ∀ y : Config 2 (2*n),
      Apart y s b → (∀ i j, radius (y i - y j) ≤ R) →
      1 ≤ s ^ δ * cosine P (neutral n) y ^ 2 := by
  obtain ⟨c,K,hc,hK,hl⟩ := lower hν hS hp h hT ht hz hg hR n
  obtain ⟨a,ha,hf⟩ := charge_floor hc hK hδ
  refine ⟨a,ha,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with s hs hs' b hb y hy hd
  have hp' := zero_lt_one.trans_le hs'
  exact hs b hb _ (hl y _ ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hs' (neg_nonpos.mpr hb.1.le)⟩ hy hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
