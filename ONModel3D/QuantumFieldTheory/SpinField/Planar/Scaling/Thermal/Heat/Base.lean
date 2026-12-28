module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Uniform Wick control of the initial magnetic class on the actual
heated realization. The argument uses the growth comparison before any
iteration with the one-sided heat budget. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Infrared (Dipole Cubic)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {t η : ℝ} {ℓ : ℕ → ℕ} {P Q : FieldLaw 2}
    {H A : Dipole} {r : Spacing}

/-- Only the outer scale has to be larger than the inner radius. -/
theorem base_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hH : H.Inside)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) :
    ∃ C > (0 : ℝ), ∀ r : Spacing, ∀ s : ℝ, r.val ≤ s → ∀ v ∈ base P H A r s,
      |v| ≤ C * profile P s := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have hrad := Reheat.kernel_radial hν hS hp h hT ht hz
  choose C hC he using fun γ : Cubic => Kernel.normalized_bound hg hrad (hH.rotate γ) hA ha
  have hn (γ : Cubic) (_ : γ ∈ Finset.univ) := (hC γ).le
  have hc : 0 ≤ ∑ γ, C γ := Finset.sum_nonneg hn
  refine ⟨(∑ γ, C γ) + 1, by positivity, fun r s hrs v hv => ?_⟩
  obtain ⟨hs, γ, u, hu, rfl⟩ := hv
  have hw := Kernel.connected_wick hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated
    (Kernel.injective (r := r) (s := ⟨s,hs⟩) hH hi hA ha hrs γ u hu)
  refine (he γ r ⟨s,hs⟩ hrs u hu hw).trans (mul_le_mul_of_nonneg_right ?_ (hg.positive s hs).le)
  exact (Finset.single_le_sum hn (Finset.mem_univ γ)).trans (le_add_of_nonneg_right zero_le_one)

/-- Under the strict two-power comparison, the initial class already
has a decaying upper bound. The heat argument improves its exponent. -/
theorem base_power (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hz : Tendsto (fun i => rate betaChi T m (ℓ i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (hH : H.Inside)
    (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2)) (hA : A.Outside)
    (ha : Separated A) (r : Spacing) :
    Bound (base P H A r) (-(1 + η)) := by
  obtain ⟨B,hB,hb⟩ := base_estimate hν hS hp h hT ht hz hg.relative hH hi hA ha
  obtain ⟨c,_,hc,_,he⟩ := hg.growth
  have hp₁ := hg.positive 1 zero_lt_one
  refine ⟨B * (profile P 1 / c), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop r.val, eventually_ge_atTop 1] with s hs hs' v hv
  have hsp := zero_lt_one.trans_le hs'
  have hd := (he 1 s zero_lt_one hs').1
  rw [div_one] at hd
  refine (hb r s hs v hv).trans ?_
  rw [mul_assoc, Real.rpow_neg hsp.le, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hc]
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
