module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Weak

/-! The survival estimate for a single arrival state. The rate and the opening of the cone are chosen before its depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation Threshold
open Critical (Spacing)
open Harmonic (Limit.Joint Volume.mass)
open Bridge.Prediction (Shrink)
open Height.Wave (Space)
open Long.Profile (Selected)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Spacing → SpinConfiguration 2 → Field 2}
  {η ρ α ξ V B C κ : ℝ} {M L m : ℕ} {v : ℕ → ℕ} {S : ℕ → Arrival} {e : ℕ → Space}

theorem depth_power (ξ : ℝ) (m : ℕ) : (((2:ℝ)^m)⁻¹)^(-ξ) = (2:ℝ)^(ξ*m) := by
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num),mul_comm]

/-- Along one joint limit the survival at a fixed depth is eventually small. -/
theorem survive_limit (hη : 0 < η) (hη' : η < 1/8) (hj : Limit.Joint ν η atTop v)
    (hS : ∀ i, (S i).Ready M (v i)) (he : ∀ i, ‖e i‖ = 1)
    {𝒰 : Ultrafilter ℕ} (hu : (𝒰 : Filter ℕ) ≤ atTop) (hα : 0 < α)
    (hpos : Bridged (potential α (green ν v))) {h : Measure Space} (hh : h Set.univ ≤ 1)
    (ht : ∀ f w : Space → ℝ, Window f 5 → Window w 2 → ∀ j : ℕ,
      Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰
        (𝓝 (chain (potential α (green ν v)) w (smear f h) j)))
    (hB : 8 ≤ B) (hC : 0 < C) (hξ : ∀ U : Space → ℝ, Kernel U →
      ∀ r : ℝ, 0 < r → r < 1/4 → ∀ e : Space, ‖e‖ = 1 →
      ∀ H : Space → ℝ, LipschitzWith 1 H → (∀ x, |H x| ≤ 1) →
      ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → ρ (Set.Iio 0) = 0 →
        (∀ j : ℕ, Integrable (fun t => t^j) ρ ∧ (∫ t, t^j ∂ρ) = chain U (rate U r B e) H j) →
        (∫ t, Real.exp (-t) ∂ρ) ≤ C * r^(-ξ) * Real.sqrt (ball U r / ball U 1))
    (hV₀ : 0 ≤ V) (hV : 4*B^4 < V*(α * Volume.mass ν atTop v 1)) (hm : 3 ≤ m) :
    ∀ᶠ i in (𝒰 : Filter ℕ), (S i).survive ν (v i) V (1/(4*B)) m (e i) ≤
      ENNReal.ofReal (6*C*((2:ℝ)^(ξ*m) * rootMass (boxSum ν) (v i) m) * (S i).row (v i)) := by
  have hf : IsFiniteMeasure h := ⟨hh.trans_lt ENNReal.one_lt_top⟩
  have hb : 0 < B := by linarith
  have hsph : Metric.sphere (0:Space) 1 ∈ 𝒰.map e :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun i => mem_sphere_zero_iff_norm.mpr (he i))
  obtain ⟨u,hu₁,hu₂⟩ := (isCompact_sphere (0:Space) 1).ultrafilter_le_nhds' (𝒰.map e) hsph
  have hue : Tendsto e 𝒰 (𝓝 u) := hu₂
  let U := potential α (green ν v)
  let r := ((2:ℝ)^m)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/4 := by
    unfold r
    rw [one_div]
    refine inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^3) ?_)
    exact pow_le_pow_right₀ (by norm_num) hm
  let w := rate U r B u
  have hw : Window w 2 := window_rate hj hη hη' hα hr B u
  let μ := fun i => (S i).law ν (v i) (plateau 4) w
  have hfin (i : ℕ) : IsFiniteMeasure (μ i) := (hS i).law_finite
  have hmom (i j : ℕ) := (hS i).law_moment hj.free (fun x => (plateau_mem 4 x).1) hw.nonneg j
  obtain ⟨τ,hτ,h₀,hτm,hlim⟩ := limit_law (μ := μ) (𝒰 := 𝒰)
    (fun i => (hS i).law_support hj.free hw.nonneg) (fun i j => (hmom i j).1)
    (fun j => (ht (plateau 4) w ((plateau_window 4).mono (by norm_num)) hw j).congr
      fun i => (hmom i j).2.symm)
  have hbound := hξ U (green_kernel hj hη hη' hα hpos) r hr hr' u
    (mem_sphere_zero_iff_norm.mp hu₁) (smear (plateau 4) h) (smear_lipschitz hh 4)
    (fun x => by rw [abs_of_nonneg (smear_mem hh 4 x).1]; exact (smear_mem hh 4 x).2) τ hτ h₀ hτm
  have hq : ball U r / ball U 1 = ball (lift (green ν v)) r / ball (lift (green ν v)) 1 := by
    rw [ball_potential,ball_potential,mul_div_mul_left _ _ hα.ne']
  let X := Real.sqrt (ball (lift (green ν v)) r / ball (lift (green ν v)) 1)
  have hX : 0 < X := Real.sqrt_pos.mpr (div_pos (ball_pos hj hη hη' hr) (ball_pos hj hη hη' one_pos))
  have hp : 0 < (2:ℝ)^(ξ*m) := by positivity
  rw [hq,depth_power] at hbound
  have hrate : ∀ᶠ i in atTop, ∀ t ∈ Finset.range (m+1),
      B^4/(α * ball (lift (green ν v)) (((2:ℝ)^t)⁻¹)) ≤
        V * boxSum ν (2^(v i)) / boxSum ν (2^(v i-t)) :=
    (Filter.eventually_all_finset _).mpr fun t _ => shell_rate hj hη hη' hα (by positivity) hV t
  have hnear : ∀ᶠ i in (𝒰 : Filter ℕ), ‖e i - u‖ ≤ 1/(2*B) := by
    have hd := (hue.sub_const u).norm
    rw [sub_self,norm_zero] at hd
    exact (hd.eventually (gt_mem_nhds (by positivity : 0 < 1/(2*B)))).mono fun _ h => le_of_lt h
  have hsmall : ∀ᶠ i in (𝒰 : Filter ℕ), (∫ t, Real.exp (-t) ∂μ i) < 2*(C * (2:ℝ)^(ξ*m) * X) :=
    hlim.eventually (gt_mem_nhds (hbound.trans_lt (by
      have : 0 < C * (2:ℝ)^(ξ*m) * X := by positivity
      linarith)))
  filter_upwards [hrate.filter_mono hu,hnear,hsmall,(root_limit hj hη hη' m).filter_mono hu,
    (hj.grows.eventually_ge_atTop m).filter_mono hu] with i h₁ h₂ h₃ h₄ h₅
  have hc : (S i).Covered ν (v i) V (1/(4*B)) m (e i) w := covered hj hη hη' hα hb h₂ h₅
    fun t ht => h₁ t (Finset.mem_range.mpr (by omega))
  refine ((hS i).survive_le hj.free hV₀ hw.nonneg hc).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_right (h₃.le.trans ?_) (hS i).row_pos.le
  have h₆ := mul_le_mul_of_nonneg_left h₄.le (by positivity : 0 ≤ 2*(C * (2:ℝ)^(ξ*m)))
  change 2*(C*(2:ℝ)^(ξ*m)) * X ≤ _ at h₆
  linarith only [h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
