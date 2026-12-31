module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local comparison and interpolation apply simultaneously at
all the strengths in a fixed positive range of ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Critical Critical.Interaction Filter Real Set NonGaussian MeasureTheory
open Loop.Source (strength)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {m T : ι → ℝ}
    {a Δ κ K v B : ℝ} {Q : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

theorem setup (hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hk : κ < 1) (hm : Tendsto m l atTop)
    (ha : 0 < a) (ht : ∀ᶠ i in l, a*m i^(3-Δ) ≤ T i)
    (hT : Order l m (3-Δ) T) (hB : 0 < B)
    (hR : ∀ᶠ R : ℝ in atTop, Screen.Shields hu (Collar.lower (3-Δ) a) R (B/R^count)) :
    ∀ᶠ i in l, Collar.Setup hu κ a (T i) (m i) (m i ^ narrow) (m i ^ resolution)
      (chargeAt B (m i)) (m i ^ step) (m i ^ reach) := by
  have h : 0 < 3-Δ := by linarith only [hΔ.2]
  have ht' := tendsto_atTop_mono' l ht (((tendsto_rpow_atTop h).comp hm).const_mul_atTop ha)
  have hs := radius hm narrow
  have h₁ : ∀ᶠ i in l, 0 ≤ Rim.odd Δ (T i) (2*m i ^ narrow) := by
    filter_upwards [ht'.eventually_gt_atTop 0,hm.eventually_gt_atTop 0] with i hi hi'
    have := Rim.slope_pos h
    unfold Rim.odd
    positivity
  have h₂ : ∀ᶠ i in l, 0 ≤ Rim.even Δ (T i) (2*m i ^ narrow) := by
    filter_upwards [ht'.eventually_gt_atTop 0,hm.eventually_gt_atTop 0] with i hi hi'
    have := Rim.curve_pos h
    unfold Rim.even
    positivity
  have ho := compact_ready hu hm hΔ (hT.odd (hs.left 2)) h₁ ha ht
  have he := compact_ready hu hm hΔ ((hT.even (hs.left 2)).raise (by linarith only)) h₂ ha ht
  filter_upwards [ht'.eventually_ge_atTop 1,hm.eventually_ge_atTop 1,ht,
    (hs.small hm (by norm_num [narrow])).eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    (distance_large hm).eventually hR,ho,he] with i ht₁ hm₁ ht₂ hs₁ hR₁ ho₁ he₁
  have hp := zero_lt_one.trans_le hm₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have hA := Collar.upper_two (3-Δ) hk ht₀.le
  refine ⟨⟨by linarith only [hΔ.1],by linarith only [hΔ.2]⟩,hk,ha,by linarith only [ht₁,hA],
    ht₀,hp,ht₂,rpow_pos_of_pos hp _,hs₁,rpow_pos_of_pos hp _,?_,screen_nonneg hB hp,hR₁,
    one_le_rpow hm₁ (by norm_num [step]),rpow_le_rpow_of_exponent_le hm₁
      (by norm_num [step,reach]),ho₁,he₁⟩
  rw [show m i * m i ^ resolution = m i ^ (1+resolution) by rw [rpow_add hp,rpow_one]]
  exact (rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num [resolution])).trans one_le_two

include hc in
theorem comparison (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hk : κ < 1) (hm : Tendsto m l atTop)
    (ha : 0 < a) (ht : ∀ᶠ i in l, a*m i^(3-Δ) ≤ T i)
    (hT : Order l m (3-Δ) T) (K : ℝ) :
    ∃ B D : ℝ, ∀ᶠ i in l, 2 ≤ m i ∧
      Collar.Setup u₀ κ a (T i) (m i) (m i ^ narrow) (m i ^ resolution)
        (chargeAt B (m i)) (m i ^ step) (m i ^ reach) ∧
      Bridge.price u₀ K κ (T i) (m i ^ narrow) (m i ^ resolution)
        (chargeAt B (m i)) (m i ^ step) (m i ^ reach) ≤ D * m i ^ decay := by
  have h : 0 < 3-Δ := by linarith only [hΔ.2]
  obtain ⟨B,hB,hR⟩ := Screen.shields hν hS hp hQ hd hc (Collar.lower_pos (3-Δ) ha) count
  have hh := setup u₀ hΔ hk hm ha ht hT hB hR
  have ht' := tendsto_atTop_mono' l ht (((tendsto_rpow_atTop h).comp hm).const_mul_atTop ha)
  have h₁ := pressure hν hS hp hQ hd hc hm ht' hT
  have h₂ := pressure hν hS hp hQ hd hc hm (ht'.const_mul_atTop two_pos) (hT.left 2)
  have h₃ := pressure hν hS hp hQ hd hc hm
    (ht'.const_mul_atTop (add_pos two_pos (rpow_pos_of_pos (sub_pos.mpr hk) (-(3-Δ)))))
    (hT.left _)
  obtain ⟨D,_,hD⟩ := total u₀ hm hΔ hT ha ht (screen_price hm B) h₁ h₂ (κ := κ) h₃ K
  refine ⟨B,D,?_⟩
  filter_upwards [hm.eventually_ge_atTop 2,hh,hD] with i hi hj hk
    using ⟨hi,hj,(le_abs_self _).trans hk.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
