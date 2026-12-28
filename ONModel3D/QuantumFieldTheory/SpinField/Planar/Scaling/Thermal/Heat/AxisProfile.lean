module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.AxisRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The outer magnetic probe in the heat test has bounded derivatives
uniformly over the positive axis. No scale homogeneity of the heated
profile enters this estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian Set
open Critical.Drop (axial)
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {r K : ℝ}

namespace Axis

/-- Extension before division by the outer expectation. -/
theorem profile_extension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hr : 0 < r) (hK : 0 ≤ K) (hk : profile P (r/2) < K) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F half ∧ (∀ z ∈ half, ‖F z‖ ≤ K) ∧
      ∀ x ∈ Icc (0:ℝ) 1, F x = ↑(profile P ((1+x)*r)) := by
  let d (n : ℕ) := ⌊r/2 * ℓ n⌋₊
  let a (n : ℕ) := (probeUnit ν S p (reciprocal (ℓ n) (h.pos n))).val ^ 2
  have hn : Tendsto (fun n => (ℓ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop
  have hd : Tendsto (fun n => (d n : ℝ)/ℓ n) atTop (𝓝 (r/2)) :=
    (tendsto_nat_floor_mul_div_atTop (half_pos hr).le).comp hn
  have hb := (Reheat.tendsto_axial hν hS hp h hT ht (half_pos hr) hd).eventually_le_const hk
  choose G hG hB he using fun n => row (Reheat.row T t (ℓ n)) (d n)
    (mul_pos hr (Nat.cast_pos.mpr (h.pos n))) (show 0 ≤ a n from sq_nonneg _) hK
  refine extension hK hG hB (f := fun x => profile P ((1+x)*r)) ?_
  intro x hx
  let b (n : ℕ) := ⌊(x+1/2)*r * ℓ n⌋₊
  have hx' : 0 < (x+1/2)*r := mul_pos (by linarith [hx.1]) hr
  have h₁ : Tendsto (fun n => (b n : ℝ)/ℓ n) atTop (𝓝 ((x+1/2)*r)) :=
    (tendsto_nat_floor_mul_div_atTop hx'.le).comp hn
  have h₂ : Tendsto (fun n => ((d n + b n : ℕ) : ℝ)/ℓ n) atTop (𝓝 ((1+x)*r)) := by
    rw [show (1+x)*r = r/2 + (x+1/2)*r by ring]
    simpa only [Nat.cast_add,add_div] using hd.add h₁
  refine ⟨fun n => node (r * ℓ n) (b n),?_,?_⟩
  · have h₃ := (h₁.div_const r).sub_const (1/2)
    rw [mul_div_cancel_right₀ _ hr.ne',add_sub_cancel_right] at h₃
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h₃).congr fun n => ?_
    simp only [Function.comp_apply,node]
    congr 1
    ring
  · have h₃ := Reheat.tendsto_axial hν hS hp h hT ht
      (mul_pos (by linarith [hx.1]) hr : 0 < (1+x)*r) (y := fun n => d n + b n) h₂
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h₃).congr' ?_
    filter_upwards [Reheat.eventually_band hT ht h.strict.tendsto_atTop,hb,
      h₁.eventually_const_lt hx'] with n hβ h₄ h₅
    have hb' : 0 < b n := by
      by_contra! ht'
      simp [Nat.eq_zero_of_le_zero ht'] at h₅
    exact (he n (free_regular (Length.in_band hβ)) h₄ (b n) hb').symm

end Axis

/-- At every fixed order the normalized radial probe admits a
single uniform constant for all positive external separations. -/
theorem profile_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (n : ℕ) :
    ∃ B > (0:ℝ), ∀ r > (0:ℝ), Probe n B (fun x => profile P ((1+x)*r) / profile P r) := by
  obtain ⟨D,hD,hd⟩ := hg.ratio
  have hD' := zero_lt_one.trans_le hD
  let K := 4*D+1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(n+2).factorial * K / (1/4:ℝ) ^ (n+2),by positivity,fun r hr => ?_⟩
  have hp' := hg.positive r hr
  have hh := (hd _ _ (half_pos hr) (half_le_self hr.le)).2
  rw [show r/(r/2) = 2 by field_simp] at hh
  have hb : profile P (r/2) < K * profile P r := by unfold K; linarith
  obtain ⟨F,hF,hb',he⟩ := Axis.profile_extension hν hS hp h hT ht hr (by positivity) hb
  refine Axis.probe (hF.div_const (profile P r : ℂ)) (fun z hz => ?_) (fun x hx => ?_) n
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp'.le,div_le_iff₀ hp']
    exact hb' z hz
  · rw [he x hx,Complex.ofReal_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
