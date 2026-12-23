module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Site
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! Transfer the reflected expectation from the free state to a finite free box. The error is the total variation distance on the sites in use, multiplied by a uniform bound for the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean)
open Projection StatisticalMechanics StatisticalMechanics.CenterPlane
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology
variable {D Λ : Finset Site} {v V V' : Site → ℝ} {s c δ M m : ℝ}

/-- Expectations in the box agree with the free state on the sites D, uniformly in the test. -/
def Near (D Λ : Finset Site) (δ : ℝ) :=
  ∀ F : Pattern 2 D → ℝ, Measurable F → (∀ η, ‖F η‖ ≤ 1) →
    ‖(∫ σ, F (fun x => σ x.val) ∂(XY.freeLaw betaChi Λ).toMeasure) -
      ∫ σ, F (fun x => σ x.val) ∂(XY.freeState betaChi).toMeasure‖ < δ

theorem near_eventually (D : Finset Site) (hd : 0 < δ) :
    ∀ᶠ Λ : Finset Site in atTop, Near D Λ δ :=
  XY.freeLaw_window_left (t := fun _ => betaChi) (Ω := id) NonGaussian.Threshold.betaChi_pos.le tendsto_const_nhds
    (.of_forall fun _ => ⟨NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩) (fun S => eventually_ge_atTop S) D 1 hd

theorem continuous_siteWave (D : Finset Site) (V V' v : Site → ℝ) (s c : ℝ) :
    Continuous (siteWave D V V' v s c) :=
  (((continuous_siteDial _ _).sub continuous_const).mul
    ((continuous_siteDial _ _).sub continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_siteField _ _)))

theorem siteDial_bound (D : Finset Site) (V : Site → ℝ) (σ : SpinConfiguration 2) :
    |siteDial D V σ| ≤ ∑ x ∈ D, |V x| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_pow,Circle.norm_coe,one_pow]

theorem siteField_bound (D : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration 2) :
    |siteField D v σ| ≤ 2 * ∑ x ∈ D, |v x| := by
  rw [siteField,abs_mul,abs_two]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)) zero_le_two
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h := EuclideanSpace.norm_sq_eq (σ x).val
  rw [norm_eq_of_mem_sphere,one_pow] at h
  have hs := Finset.single_le_sum (f := fun i => ‖(σ x).val i‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ (0 : Fin 2))
  exact abs_le_one_iff_mul_self_le_one.mpr (by
    rw [← pow_two,← sq_abs]
    exact hs.trans h.ge)

theorem siteWave_bound (hV : ∑ x ∈ D, |V x| ≤ M) (hV' : ∑ x ∈ D, |V' x| ≤ M)
    (hv : ∑ x ∈ D, |v x| ≤ m) (s c : ℝ) (σ : SpinConfiguration 2) :
    |siteWave D V V' v s c σ| ≤ (M+|c|)^2 * Real.exp (2 * |s| * m) := by
  have h₁ {F : Site → ℝ} (h : ∑ x ∈ D, |F x| ≤ M) : |siteDial D F σ - c| ≤ M + |c| :=
    (abs_sub _ _).trans (add_le_add ((siteDial_bound D F σ).trans h) le_rfl)
  have h₂ : s * siteField D v σ ≤ 2 * |s| * m := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((siteField_bound D v σ).trans
      (mul_le_mul_of_nonneg_left hv zero_le_two)) (abs_nonneg s)).trans_eq (by ring)
  rw [siteWave,abs_mul,abs_mul,Real.abs_exp,pow_two]
  exact mul_le_mul (mul_le_mul (h₁ hV) (h₁ hV') (abs_nonneg _) ((abs_nonneg _).trans (h₁ hV)))
    (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (mul_self_nonneg _)

theorem box_lower {n : Normal} {k : ℤ} (h : Near D Λ δ)
    (hD : ∀ x ∈ D, n.mirror k x ∈ D) (hV : ∀ x, V x ≠ 0 → k ≤ n.ht x)
    (hv : ∀ x, v (n.mirror k x) = v x) (hM : ∑ x ∈ D, |V x| ≤ M) (hm : ∑ x ∈ D, |v x| ≤ m)
    (hM' : 0 < M) (s c : ℝ) :
    -((M+|c|)^2 * Real.exp (2 * |s| * m) * δ) ≤
      ∫ σ, siteWave D V (V ∘ n.mirror k) v s c σ ∂(XY.freeLaw betaChi Λ).toMeasure := by
  let W := siteWave D V (V ∘ n.mirror k) v s c
  let C := (M+|c|)^2 * Real.exp (2 * |s| * m)
  have hC : 0 < C := mul_pos (pow_pos (add_pos_of_pos_of_nonneg hM' (abs_nonneg c)) 2) (Real.exp_pos _)
  have hs : ∑ x ∈ D, |(V ∘ n.mirror k) x| ≤ M := by
    rw [← mirror_sum hD (fun x => |V x|)] at hM
    exact hM
  have hb := siteWave_bound hM hs hm s c
  let F (η : Pattern 2 D) := C⁻¹ * W (fillRegion D XY.aligned η)
  have hF : Continuous F := continuous_const.mul
    ((continuous_siteWave ..).comp (continuous_fill D XY.aligned))
  have he (σ : SpinConfiguration 2) : F (fun x => σ x.val) = C⁻¹ * W σ := by
    have hh (x) (hx : x ∈ D) : fillRegion D XY.aligned (fun x : ↥D => σ x.val) x = σ x := by
      simp [fillRegion,hx]
    dsimp only [F,W,siteWave]
    rw [siteDial_congr fun x hx _ => hh x hx,siteDial_congr fun x hx _ => hh x hx,
      siteField_congr fun x hx _ => hh x hx]
  have hn := h F hF.measurable fun η => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hC)]
    exact (mul_le_mul_of_nonneg_left (hb _) (inv_pos.mpr hC).le).trans_eq (inv_mul_cancel₀ hC.ne')
  simp only [he,integral_const_mul] at hn
  have hp := mul_nonneg (inv_pos.mpr hC).le
    (site_positive (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le) hD hV hv s c)
  have hl := (abs_lt.mp hn).1
  have hz : -δ ≤ C⁻¹ * ∫ σ, W σ ∂(XY.freeLaw betaChi Λ).toMeasure := by linarith only [hp,hl]
  have := mul_le_mul_of_nonneg_left hz hC.le
  rw [← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at this
  linarith only [this,show C * -δ = -((M+|c|)^2 * Real.exp (2 * |s| * m) * δ) by unfold C; ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
