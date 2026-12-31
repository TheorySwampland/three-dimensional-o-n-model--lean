module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Bounds
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Pressure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the scale orbit inside the magnetic first
moment. The resulting zero will remove the zeroth order angular
derivative at the seam of a bridge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial

open Real Set Filter MeasureTheory Critical
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Strong (dilated scale_weight dilated_upper)
open Stress.Geometry (radius_smul interaction_radius)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Collision.Mirror (point)
open scoped Topology ContDiff

variable {d Δ U A s K : ℝ} {f : ℝ → ℝ}

theorem mean_deriv (φ : Mean.Functional)
    {F D : ℝ → Point 2 → ℝ} {G : Point 2 → ℝ}
    (hi : ∀ s ∈ Icc (1/2:ℝ) 2, Integrable (F s)) (hg : Integrable G)
    (hd : ∀ s ∈ Icc (1/2:ℝ) 2, ∀ x, HasDerivAt (fun r => F r x) (D s x) s)
    (hb : ∀ s ∈ Icc (1/2:ℝ) 2, ∀ x, |D s x| ≤ G x)
    (hD : Measurable (D 1)) :
    HasDerivAt (fun s => Mean.eval φ (F s)) (Mean.eval φ (D 1)) 1 := by
  let I := Icc (1/2:ℝ) 2
  have h₁ : (1:ℝ) ∈ I := by norm_num [I]
  have hI : ∀ᶠ s in 𝓝[≠] (1:ℝ), s ∈ I :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  let q := fun s : ℝ => if s ∈ I then (fun x => (s-1)⁻¹ * (F s x - F 1 x)) else 0
  have hq (s : ℝ) : Integrable (q s) := by
    unfold q
    split
    · rename_i hs
      exact ((hi s hs).sub (hi 1 h₁)).const_mul _
    exact integrable_zero _ _ _
  have hle (s : ℝ) (x) : |q s x| ≤ G x := by
    have hn := (abs_nonneg _).trans (hb 1 h₁ x)
    by_cases hs : s ∈ I
    · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => F s x)
        (f' := fun s => D s x) (fun s hs => (hd s hs x).hasDerivWithinAt)
        (fun s hs => hb s hs x) (convex_Icc _ _) h₁ hs
      unfold q
      rw [ite_eq_left hs,abs_mul,abs_inv]
      rcases eq_or_ne s 1 with rfl|he
      · simpa using hn
      rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he)),mul_comm]
      exact h
    simpa only [q,ite_eq_right hs,Pi.zero_apply,abs_zero] using hn
  have ht : ∀ᵐ x, Tendsto (fun s => q s x) (𝓝[≠] (1:ℝ)) (𝓝 (D 1 x)) := by
    refine .of_forall fun x => (hd 1 h₁ x).tendsto_slope.congr' ?_
    filter_upwards [hI] with s hs
    unfold q
    rw [slope_def_field,ite_eq_left hs,div_eq_inv_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have hj : Integrable (D 1) :=
    hg.mono' hD.aestronglyMeasurable (.of_forall fun x => hb _ h₁ x)
  refine (Mean.dominated φ hq hj hg hle ht).congr' ?_
  filter_upwards [hI] with s hs
  unfold q
  rw [ite_eq_left hs,slope_def_field,div_eq_inv_mul,Mean.smul φ _
    (show Integrable (fun x => F s x - F 1 x) from (hi s hs).sub (hi 1 h₁)),
    Mean.sub φ (hi s hs) (hi 1 h₁)]

theorem scale_raw (hs : 0 < s) (Δ U : ℝ) (f : ℝ → ℝ) (x : Point 2) :
    dilated Δ s (radial (3-Δ) U f) x = s^(Δ-3) * raw (3-Δ) U f (s⁻¹ * radius x) := by
  rw [dilated,← raw_eq,interaction_radius,radius_smul (inv_pos.mpr hs).le]
  rfl

theorem Regular.scale_deriv (h : Regular f) (hs : 0 < s) (Δ U : ℝ) (x : Point 2) :
    HasDerivAt (fun t => dilated Δ t (radial (3-Δ) U f) x)
      (s^(Δ-3) * s⁻¹ * drift (3-Δ) U f (s⁻¹ * radius x)) s := by
  have h₁ := (hasDerivAt_id' s).rpow_const (p := Δ-3) (Or.inl hs.ne')
  have h₂ := ((hasDerivAt_id' s).inv hs.ne').mul_const (radius x)
  have h₃ := h₁.mul ((h.raw_deriv (3-Δ) U (s⁻¹ * radius x)).comp s h₂)
  refine (h₃.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hs] with t ht
    exact scale_raw ht _ _ _ _
  change 1 * (Δ-3) * s^(Δ-3-1) * raw (3-Δ) U f (s⁻¹ * radius x) +
    s^(Δ-3) * (slope (3-Δ) U f (s⁻¹ * radius x) * (-1/s^2 * radius x)) = _
  rw [rpow_sub_one hs.ne',drift_eq]
  ring

theorem scale_bound (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hU : 0 < U)
    (hk : ∀ t, |t| ≤ 1 → |f t| ≤ K ∧ |deriv f t| ≤ K)
    (hs : s ∈ Icc (1/2:ℝ) 2) (x : Point 2) :
    |s^(Δ-3) * s⁻¹ * drift (3-Δ) U f (s⁻¹ * radius x)| ≤
      8*U*K*2^(3-Δ) * Sphere.weight (3-Δ) x := by
  have hd : 3-Δ ∈ Icc (0:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have h₀ : 0 < s := by linarith only [hs.1]
  have h₂ : s⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h₀]; linarith only [hs.1]
  have hK := (abs_nonneg _).trans (hk 0 (by norm_num)).1
  have h₃ : factor (3-Δ) (s⁻¹ * radius x) = Sphere.weight (3-Δ) (s⁻¹ • x) := by
    rw [Sphere.weight,interaction_radius,interaction_radius,radius_smul (inv_pos.mpr h₀).le]
    rfl
  have hh := (bounded hd hU hk (s⁻¹ * radius x)).2.2
  rw [h₃] at hh
  have ha := scale_weight h₀ hd.1 x
  rw [show -(3-Δ) = Δ-3 by ring] at ha
  have hp := rpow_pos_of_pos h₀ (Δ-3)
  have hw := (Sphere.weight_pos (3-Δ) x).le
  have hb := ha.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow
    (le_max_of_le_left h₀.le) (max_le hs.2 h₂) hd.1) hw)
  rw [abs_mul,abs_of_pos (mul_pos hp (inv_pos.mpr h₀))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hp.le) hh (abs_nonneg _) (by positivity)).trans ?_
  exact (le_of_eq (by ring : s^(Δ-3)*2*(4*U*K*Sphere.weight (3-Δ) (s⁻¹ • x)) =
    8*U*K*(s^(Δ-3)*Sphere.weight (3-Δ) (s⁻¹ • x)))).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*U*K)).trans_eq (by ring))

theorem zero {Q : FieldLaw 2} {c : ℝ} {X : Lp ℝ 2 Q.toMeasure} {φ : Mean.Functional}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 ≤ A) (hU : 0 < U)
    (hf : Regular f) (h : Upper (3-Δ) A (radial (3-Δ) U f))
    (hx : Density.Bulk hu (radial (3-Δ) U f) X) (hφ : Mean.Law hu X φ) :
    Mean.eval φ (fun x => drift (3-Δ) U f (radius x)) = 0 := by
  let D := fun s x => s^(Δ-3) * s⁻¹ * drift (3-Δ) U f (s⁻¹ * radius x)
  obtain ⟨K,_,hk⟩ := hf.bound
  have hδ := MirrorCap.Shift.dimension hΔ
  have he (x : Point 2) : radial (3-Δ) U f (point 0 x) = radial (3-Δ) U f x := by
    rw [← raw_eq,← raw_eq,Sphere.reflection_radius]
  refine Density.tangent hc hr hz hδ hA (hf.smooth _ _) h he hx hφ ?_
  have hd : D 1 = fun x => drift (3-Δ) U f (radius x) := by funext x; simp [D]
  rw [← hd]
  refine mean_deriv φ (D := D) ?_ ((Sphere.weight_integrable (d := 3-Δ)
    (by linarith only [hΔ.2])).const_mul (8*U*K*2^(3-Δ))) (fun s hs x =>
      hf.scale_deriv (by linarith only [hs.1]) _ _ _) (fun _ hs => scale_bound hΔ hU hk hs) ?_
  · intro s hs
    have hp : 0 < s := by linarith only [hs.1]
    refine Density.bulk_integrable hδ ?_ (dilated_upper hp (by linarith only [hΔ.2]) hA h)
    exact measurable_const.mul ((hf.smooth _ _).continuous.measurable.comp (by fun_prop))
  rw [hd]
  exact (hf.drift_cont _ _).measurable.comp Stress.Geometry.continuous_radius.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Radial
