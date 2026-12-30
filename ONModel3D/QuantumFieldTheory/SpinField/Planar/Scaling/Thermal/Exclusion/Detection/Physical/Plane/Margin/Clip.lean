module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trial
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! Truncate a positive conditional density at a fixed height.
The resulting bounded angular reading controls its own tail, and
the elementary projection inequality tests the clipping error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin

open Filter MeasureTheory StatisticalMechanics
open Wall (vacuum)
open Wall.Separation.Patch
open scoped Topology

variable {D : Set Site} {U Z : Reading} {μ : Measure (SpinConfiguration 2)}
    {a c : ℝ}

def clip (a c : ℝ) (D : Set Site) (U : Reading) : Reading :=
  fun σ => min 1 (c * predictOld D U σ / a)

theorem clip_valid (D : Set Site) (ha : 0 < a) (hc : 0 ≤ c) (hu : Valid U) :
    Valid (clip a c D U) := by
  have hh := predictOld_valid D hu
  exact ⟨measurable_const.min ((measurable_const.mul hh.1).div_const _),
    fun σ => ⟨le_min zero_le_one (div_nonneg (mul_nonneg hc (hh.2 σ).1) ha.le),min_le_left ..⟩⟩

theorem clip_on (a c : ℝ) (D : Set Site) (U : Reading) : DependsOn (clip a c D U) D := by
  intro σ τ he
  unfold clip
  rw [predictOld_on D U he]

private theorem below (D : Set Site) (U : Reading) (ha : 0 < a) (c : ℝ) (σ) :
    a * clip a c D U σ ≤ c * predictOld D U σ :=
  (le_div_iff₀' ha).mp (min_le_right ..)

theorem clip_mass [IsProbabilityMeasure μ] (D : Set Site)
    (ha : 0 < a) (hs : Subdensity μ c U) :
    (∫ σ, clip a c D U σ ∂vacuum) ≤ a⁻¹ := by
  have hu := hs.2.1
  have hi := (predictOld_valid D hu).int vacuum
  have hm := hs.marginal (B := D) (Y := 1) ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    (fun _ _ _ => rfl)
  simp only [Pi.one_apply,mul_one,integral_const,probReal_univ,one_smul] at hm
  rw [← one_div,le_div_iff₀' ha,← integral_const_mul]
  exact (integral_mono (((clip_valid D ha hs.1.le hu).int _).const_mul _) (hi.const_mul _)
    (below D U ha c)).trans ((integral_const_mul _ _).trans_le hm)

theorem clip_loss (D : Set Site) (ha : 0 < a) (hs : Subdensity μ c U) :
    loss vacuum (fun σ => c * predictOld D U σ) (fun σ => a * clip a c D U σ) ≤
      ∫ σ, clip a c D U σ ∂μ := by
  have hu := predictOld_valid D hs.2.1
  have hx := clip_valid D ha hs.1.le hs.2.1
  refine le_trans ?_ (hs.marginal hx (clip_on ..))
  rw [loss,← integral_const_mul]
  refine integral_mono (((hu.int _).const_mul c).sub ((hx.int _).const_mul a)).abs
    (((hu.mul hx).int _).const_mul c) fun σ => ?_
  change |c * predictOld D U σ - a * clip a c D U σ| ≤ c * (predictOld D U σ * clip a c D U σ)
  rw [abs_of_nonneg (sub_nonneg.mpr (below D U ha c σ))]
  rcases le_total 1 (c * predictOld D U σ / a) with h|h
  · rw [clip,min_eq_left h,mul_one,mul_one]
    exact sub_le_self _ ha.le
  rw [clip,min_eq_right h,mul_div_cancel₀ _ ha.ne',sub_self]
  exact mul_nonneg hs.1.le (mul_nonneg (hu.2 σ).1
    (div_nonneg (mul_nonneg hs.1.le (hu.2 σ).1) ha.le))

private theorem point {x y p : ℝ} (ha : 0 < a) (hy : y ≤ 1)
    (he : x = min 1 (p/a)) :
    a * |x-y|^2 ≤ p*(x-y) - a*(y*(x-y)) := by
  rw [sq_abs]
  rcases le_total 1 (p/a) with ht|ht
  · rw [he,min_eq_left ht]
    have h := (one_le_div ha).mp ht
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  rw [he,min_eq_right ht]
  have hh : a*(p/a) = p := mul_div_cancel₀ _ ha.ne'
  linarith only [congrArg (fun z => z*(p/a-y)) hh]

theorem clip_difference (ha : 0 < a) (hc : 0 ≤ c) (hu : Valid U)
    (hz : Valid Z) (hd : DependsOn Z D) :
    let X := clip a c D U
    a * loss vacuum X Z ^2 ≤ c * (∫ σ, U σ * (X σ-Z σ) ∂vacuum) -
      a * (∫ σ, Z σ * (X σ-Z σ) ∂vacuum) := by
  let X := clip a c D U
  have hx := clip_valid D ha hc hu
  have hp := predictOld_valid D hu
  have hg := hx.gap hz
  have hm : MemLp (fun σ => |X σ-Z σ|) 2 vacuum :=
    MemLp.of_bound hg.1.aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hg.abs σ))
  have hi (V : Reading) (hv : Valid V) : Integrable (fun σ => V σ * (X σ-Z σ)) vacuum := by
    simp_rw [mul_sub]
    exact ((hv.mul hx).int _).sub' ((hv.mul hz).int _)
  have he : (∫ σ, U σ * (X σ-Z σ) ∂vacuum) =
      ∫ σ, predictOld D U σ * (X σ-Z σ) ∂vacuum := by
    simp_rw [mul_sub]
    rw [integral_sub ((hu.mul hx).int _) ((hu.mul hz).int _),
      integral_sub ((hp.mul hx).int _) ((hp.mul hz).int _),
      inner_predict hu hx (clip_on ..),inner_predict hu hz hd]
  dsimp only
  refine (mul_le_mul_of_nonneg_left (Stiffness.Stem.sq_integral_le hm) ha.le).trans ?_
  rw [he,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hi _ hp).const_mul c) ((hi _ hz).const_mul a)]
  refine integral_mono (hm.integrable_sq.const_mul a)
    (((hi _ hp).const_mul c).sub ((hi _ hz).const_mul a)) fun σ => ?_
  change a * |X σ-Z σ|^2 ≤ c * (predictOld D U σ * (X σ-Z σ)) -
    a * (Z σ * (X σ-Z σ))
  rw [← mul_assoc]
  exact point ha (hz.2 σ).2 rfl

theorem clip_triangle (ha : 0 < a) (hs : Subdensity μ c U) (hz : Valid Z) :
    loss vacuum (fun σ => c * predictOld D U σ) (fun σ => a * Z σ) ≤
      (∫ σ, clip a c D U σ ∂μ) + a * loss vacuum (clip a c D U) Z := by
  have hu := (predictOld_valid D hs.2.1).int vacuum
  have hx := clip_valid D ha hs.1.le hs.2.1
  refine le_trans ?_ (add_le_add (clip_loss D ha hs) le_rfl)
  unfold loss
  have hl := ((hu.const_mul c).sub' ((hx.int _).const_mul a)).abs
  have hr := ((hx.gap hz).int vacuum).const_mul a
  rw [← integral_const_mul,← integral_add hl hr]
  refine integral_mono (((hu.const_mul c).sub' ((hz.int _).const_mul a)).abs)
    (hl.add hr) fun σ => ?_
  have ht := abs_sub_le (c * predictOld D U σ) (a * clip a c D U σ) (a * Z σ)
  rwa [← mul_sub,abs_mul,abs_of_pos ha] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Margin
end
