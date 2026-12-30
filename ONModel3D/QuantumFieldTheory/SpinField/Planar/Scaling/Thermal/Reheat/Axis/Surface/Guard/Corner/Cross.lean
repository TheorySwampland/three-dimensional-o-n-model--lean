module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Meeting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two finite panels use different magnetic units, and one common
spin window. Their mutual information is small uniformly over the row
provided the larger radius is still within the mass cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Critical (slidingConstant slidingConstant_pos)
open Equator.Window
open Equator.Window.Ramp (Panel truth)
open Equator.Window.Bridge (panelUnit tags_read tags_apart)
open Detect.Window.Prediction (magnetic_pos magnetic_sq)
open Equator.Arm.Opening.Guard.Corner (Local level empty_site cube_le level_small)
open UniqueCFT.Entropy (cmi)

theorem decay {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ r : ℕ, 1 ≤ r →
    ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)), Detect.Row β μ →
      Equator.Window.Prediction.magnetic μ (k*r) ≤ η * Equator.Window.Prediction.magnetic μ r := by
  have hs := slidingConstant_pos
  obtain ⟨n,hn⟩ := exists_nat_ge (8 * slidingConstant / η^2)
  refine ⟨n+1,Nat.le_add_left _ _,fun k hk r hr β μ hμ => ?_⟩
  have hk₁ : 1 ≤ k := (Nat.le_add_left 1 n).trans hk
  have hK : (0:ℝ) < k := by exact_mod_cast hk₁
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have hR' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx := hμ.boxSum_pos r
  have hl : 8 * slidingConstant ≤ η^2 * k := by
    have h : 8 * slidingConstant / η^2 ≤ k :=
      hn.trans (by exact_mod_cast (Nat.le_succ n).trans hk)
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hm := hμ.boxSum_scale (m := r) (n := k*r) hr (Nat.le_mul_of_pos_left r hk₁)
  refine le_of_sq_le_sq ?_ (mul_nonneg hη.le (magnetic_pos hμ r).le)
  rw [mul_pow,magnetic_sq hμ,magnetic_sq hμ]
  push_cast at hm ⊢
  have hkr : 0 < (k:ℝ) * r := by positivity
  rw [div_le_iff₀ (by positivity)] at hm
  have h₁ : boxSum μ (k*r) / ((k:ℝ)*r+1)^3 ≤
      slidingConstant * (boxSum μ r / (r:ℝ)^2) * ((k:ℝ)*r)^2 / ((k:ℝ)*r)^3 :=
    div_le_div₀ (by positivity) hm (by positivity)
      (pow_le_pow_left₀ hkr.le (le_add_of_nonneg_right zero_le_one) 3)
  have h₂ : boxSum μ r / (8 * (r:ℝ)^3) ≤ boxSum μ r / ((r:ℝ)+1)^3 := by
    refine div_le_div_of_nonneg_left hx.le (by positivity) ?_
    exact (pow_le_pow_left₀ (by positivity) (show (r:ℝ)+1 ≤ 2*r by linarith only [hR']) 3).trans_eq
      (by ring)
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have he : slidingConstant * (boxSum μ r / (r:ℝ)^2) * ((k:ℝ)*r)^2 / ((k:ℝ)*r)^3 =
      8 * slidingConstant * (boxSum μ r / (8 * (r:ℝ)^3 * k)) := by
    field_simp
  have he' : η^2 * (boxSum μ r / (8 * (r:ℝ)^3)) =
      η^2 * k * (boxSum μ r / (8 * (r:ℝ)^3 * k)) := by
    field_simp
  rw [he,he']
  exact mul_le_mul_of_nonneg_right hl (by positivity)

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem local_exists {C D ν M c : ℝ} (a : Detect.Window.Bridge.Calibration β μ D C ν) (hc : 0 < c) :
    ∃ m : ℕ, Local D C ν M c m := by
  obtain ⟨_,h,_,_⟩ := a.window 0 (by simp)
  have ht := h.tolerance_pos
  obtain ⟨m,hm⟩ := exists_nat_ge (max (max 8 Critical.pointDecayConstant)
    (max (2/c) (2 * (4 * M * D^2) * C^2 / Equator.Window.Prediction.Profile.tolerance C ν)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  refine ⟨m,by exact_mod_cast h₃,h₄,?_,?_⟩
  · have := (div_le_iff₀ hc).mp h₅
    linarith only [this]
  rw [div_le_iff₀ ht] at h₆
  linarith only [h₆]

theorem whole {C D ν M c X u T₁ T₂ : ℝ} {m r q : ℕ} {J : Finset Site} {o : Site} {Y Z : Panel}
    (a : Detect.Window.Bridge.Calibration β μ D C ν) (hM : 0 ≤ M) (hr : m ≤ r) (hq : 8*r ≤ q)
    (hms : (q:ℝ)*Thermal.m β ≤ 1) {n : ℕ} {U : Finset Site}
    (hju : J ⊆ U) (hvu : move o (box (4*q)) ⊆ U) (huv : U ⊆ box n)
    (hm : Local D C ν M c m) (hX : 0 < X) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hY : Y.Fits (move o (box (2*r))) T₁)
    (hZ : Z.Fits (move o (box (2*q)) \ move o (box q)) T₂)
    (h₁ : T₁/X ≤ M / boxSum μ r) (h₂ : T₂/X ≤ M / boxSum μ q)
    (hy : ∀ x ∈ Y.support, ∀ z ∈ J, c * r ≤ ‖x - z‖)
    (hz : ∀ x ∈ Z.support, ∀ z ∈ J, c * q ≤ ‖x - z‖) (hu : 0 < u) :
    cmi (Ramp.Shell.H (sample β n) X U) Y.read (truth J) Z.read ≤
      level C D M m u (Equator.Window.Prediction.magnetic μ q / Equator.Window.Prediction.magnetic μ r) := by
  have hd : Disjoint Y.support Z.support := by
    refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hZ.1 hx')).2 ?_
    exact cube_le (by omega) (hY.1 hx)
  have ly : Y.support ⊆ U := hY.1.trans ((cube_le (by omega)).trans hvu)
  have vz : Z.support ⊆ U := (hZ.1.trans sdiff_subset).trans ((cube_le (by omega)).trans hvu)
  rw [Ramp.Shell.cmi_eq (L := Y.read) (E := truth J) (R := Z.read) (U := U) (sample β n) X
      (by rwa [Ramp.sites_read]) (by rwa [Ramp.sites_truth])
      (by rwa [Ramp.sites_read]),
    Equator.Window.Bridge.cmi_excess _ _ (Ramp.read_disjoint hd)]
  have hJ := hju.trans huv
  have hv := hvu.trans huv
  have l := ly.trans huv
  have v := vz.trans huv
  have hf := (Equator.Window.Bridge.Layout.of_table ∅ X (empty_site (Λ := box n))).excess_eq
    (Equator.Window.Bridge.Layout.of_panel Y X l) (Equator.Window.Bridge.Layout.of_panel Z X v) XY.aligned
    a.free.pos.le hJ (disjoint_empty_left _) (disjoint_empty_left _) (tags_apart hd)
  rw [tags_read,tags_read,Ramp.White.labels,image_empty,union_empty] at hf
  exact hf.trans_le (finite a hM hr hq hms hm hX hT₁ hT₂ hY hZ h₁ h₂ hy hz hv l v hu)

theorem cross (ht : Current.BoundedTwist) {L c ε : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hε : 0 < ε) : ∃ k : ℕ, 8 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)),
      Detect.Row β μ → ((k*r:ℕ):ℝ)*Thermal.m β ≤ 1 →
      ∀ (o : Site) (J : Finset Site) (Y Z : Panel),
      Y.Fits (move o (box (2*r))) L →
      Z.Fits (move o (box (2*(k*r))) \ move o (box (k*r))) L →
      (∀ x ∈ Y.support, ∀ z ∈ J, c * r ≤ ‖x - z‖) →
      (∀ x ∈ Z.support, ∀ z ∈ J, c * (k*r : ℕ) ≤ ‖x - z‖) →
      ∀ {n : ℕ} {U : Finset Site}, J ⊆ U → move o (box (4*(k*r))) ⊆ U → U ⊆ box n →
        cmi (Ramp.Shell.H (sample β n) (boxSum μ (k*r)) U)
          (panelUnit Y (boxSum μ r) (boxSum μ (k*r))).read (truth J) Z.read ≤ ε := by
  obtain ⟨D,C,ν,a⟩ := Detect.Window.Bridge.calibration_of_current ht
  let b : Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  obtain ⟨m,hm⟩ := local_exists (M := L) (a b _ (Detect.Row.of_band b)) hc
  obtain ⟨u,η,hu,hη,hlevel⟩ := level_small C D L m hε
  obtain ⟨k₀,hk₀,hdecay⟩ := decay hη
  refine ⟨max 8 k₀,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (max m 1)] with r hr β μ hμ hms o J Y Z hY hZ hy hz n U hj hv hu'
  specialize a β μ hμ
  obtain ⟨hmr,hr₁⟩ := max_le_iff.mp hr
  let k := max 8 k₀
  have hxr := hμ.boxSum_pos r
  have hxq := hμ.boxSum_pos (k*r)
  have he : L / boxSum μ r * boxSum μ (k*r) / boxSum μ (k*r) = L / boxSum μ r :=
    mul_div_cancel_right₀ _ hxq.ne'
  have hY' := Equator.Window.Bridge.panelUnit_fits (M := L / boxSum μ r * boxSum μ (k*r))
    hxr hxq he.ge hY
  refine (whole a hL.le hmr (Nat.mul_le_mul_right r (le_max_left 8 k₀)) hms hj hv hu' hm hxq (by positivity)
    hL.le hY' hZ he.le le_rfl hy hz hu).trans (hlevel _ ?_)
  exact (div_le_iff₀ (magnetic_pos hμ r)).mpr (hdecay k (le_max_right 8 k₀) r hr₁ β μ hμ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
