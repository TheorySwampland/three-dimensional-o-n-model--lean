module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two panels at far apart scales are almost independent after an exact
record at a positive fraction of either scale. The required ratio of the
scales depends only on the precision, the fraction and the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Window
open Window.Ramp (Panel truth)
open Window.Bridge (panelUnit tags_read tags_apart)
open Window.Prediction (magnetic_pos)
open UniqueCFT.Entropy (cmi)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem cube_le {o : Site} {a b : ℕ} (h : a ≤ b) : move o (box a) ⊆ move o (box b) :=
  map_subset_map.mpr ((monotone_nat_of_le_succ Pressure.box_succ) h)

/-- Pass to the free state on the whole lattice. -/
theorem whole {C D ν M c X u T₁ T₂ : ℝ} {m r q : ℕ} {J : Finset Site} {o : Site} {Y Z : Panel}
    (a : Window.Bridge.Calibration μ D C ν) (hM : 0 ≤ M) (hr : m ≤ r) (hq : 8*r ≤ q)
    (hm : Local D C ν M c m) (hX : 0 < X) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hY : Y.Fits (move o (box (2*r))) T₁)
    (hZ : Z.Fits (move o (box (2*q)) \ move o (box q)) T₂)
    (h₁ : T₁/X ≤ M / boxSum μ r) (h₂ : T₂/X ≤ M / boxSum μ q)
    (hy : ∀ x ∈ Y.support, ∀ z ∈ J, c * r ≤ ‖x - z‖)
    (hz : ∀ x ∈ Z.support, ∀ z ∈ J, c * q ≤ ‖x - z‖) (hu : 0 < u) :
    cmi (Ramp.White.H μ X) Y.read (truth J) Z.read ≤
      level C D M m u (Window.Prediction.magnetic μ q / Window.Prediction.magnetic μ r) := by
  have hd : Disjoint Y.support Z.support := by
    refine disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hZ.1 hx')).2 ?_
    exact cube_le (by omega) (hY.1 hx)
  rw [Window.Bridge.cmi_excess μ X (Ramp.read_disjoint hd)]
  refine le_of_tendsto (Window.Bridge.excess_limit a.free X _ _ _) ?_
  filter_upwards [eventually_ge_atTop (J ∪ move o (box (4*q)))] with Λ hΛ
  have hJ : J ⊆ Λ := subset_union_left.trans hΛ
  have hv : move o (box (4*q)) ⊆ Λ := subset_union_right.trans hΛ
  have l : Y.support ⊆ Λ := hY.1.trans ((cube_le (by omega)).trans hv)
  have v : Z.support ⊆ Λ := (hZ.1.trans sdiff_subset).trans ((cube_le (by omega)).trans hv)
  have hf := (Window.Bridge.Layout.of_table ∅ X (empty_site (Λ := Λ))).excess_eq
    (Window.Bridge.Layout.of_panel Y X l) (Window.Bridge.Layout.of_panel Z X v) XY.aligned
    betaChi_pos.le hJ (disjoint_empty_left _) (disjoint_empty_left _) (tags_apart hd)
  rw [tags_read,tags_read,Ramp.White.labels,image_empty,union_empty] at hf
  exact hf.trans_le (finite a hM hr hq hm hX hT₁ hT₂ hY hZ h₁ h₂ hy hz hv l v hu)

theorem local_exists {C D ν M c : ℝ} (a : Window.Bridge.Calibration μ D C ν) (hc : 0 < c) :
    ∃ m : ℕ, Local D C ν M c m := by
  have ht := a.profile.tolerance_pos
  obtain ⟨m,hm⟩ := exists_nat_ge (max (max 8 Critical.pointDecayConstant)
    (max (2/c) (2 * (4 * M * D^2) * C^2 / Window.Prediction.Profile.tolerance C ν)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  refine ⟨m,by exact_mod_cast h₃,h₄,?_,?_⟩
  · have := (div_le_iff₀ hc).mp h₅
    linarith only [this]
  rw [div_le_iff₀ ht] at h₆
  linarith only [h₆]

/-- The level becomes small when the ratio of the magnetic units does. -/
theorem level_small (C D M : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u η : ℝ, 0 < u ∧ 0 < η ∧ ∀ t : ℝ, t ≤ η → level C D M m u t ≤ ε := by
  let A := 31250 * (M * D^2)^2
  let K := 256 * Window.Bridge.expense C m^2
  let Q := second C m
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  have hQ : 0 ≤ Q := by unfold Q second; positivity
  let u := 1 + 2 * A * Q / ε
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu' : 0 < u := zero_lt_one.trans_le hu
  refine ⟨u,ε / (2 * (A * K * u + 1)),hu',by positivity,fun t ht => ?_⟩
  have h₁ : A * K * u * t ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hε]
  have h₂ : A * Q / u^6 ≤ ε / 2 := by
    refine (div_le_div_of_nonneg_left (by positivity) hu' (le_self_pow₀ hu (by decide))).trans ?_
    rw [div_le_iff₀ hu']
    have he : ε / 2 * u = ε / 2 + A * Q := by
      unfold u
      field_simp
    rw [he]
    linarith only [hε]
  calc
    level C D M m u t = A * K * u * t + A * Q / u^6 := by unfold level A K Q; ring
    _ ≤ ε := by linarith only [h₁,h₂]

theorem cross (hμ : IsFreeBoundaryState betaChi μ) {L c ε : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hε : 0 < ε) : ∃ k : ℕ, 8 ≤ k ∧ ∀ᶠ r : ℕ in atTop, ∀ (o : Site) (J : Finset Site) (Y Z : Panel),
      Y.Fits (move o (box (2*r))) L →
      Z.Fits (move o (box (2*(k*r))) \ move o (box (k*r))) L →
      (∀ x ∈ Y.support, ∀ z ∈ J, c * r ≤ ‖x - z‖) →
      (∀ x ∈ Z.support, ∀ z ∈ J, c * (k*r : ℕ) ≤ ‖x - z‖) →
        cmi (Ramp.White.H μ (boxSum μ (k*r)))
          (panelUnit Y (boxSum μ r) (boxSum μ (k*r))).read (truth J) Z.read ≤ ε := by
  obtain ⟨D,C,ν,a⟩ := Window.Bridge.calibrated hμ
  obtain ⟨m,hm⟩ := local_exists (M := L) a hc
  obtain ⟨u,η,hu,hη,hlevel⟩ := level_small C D L m hε
  obtain ⟨k₀,hk₀,hdecay⟩ := decay hμ hη
  refine ⟨max 8 k₀,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (max m 1)] with r hr o J Y Z hY hZ hy hz
  obtain ⟨hmr,hr₁⟩ := max_le_iff.mp hr
  let k := max 8 k₀
  have hxr := boxSum_pos hμ r
  have hxq := boxSum_pos hμ (k*r)
  have he : L / boxSum μ r * boxSum μ (k*r) / boxSum μ (k*r) = L / boxSum μ r :=
    mul_div_cancel_right₀ _ hxq.ne'
  have hY' := Window.Bridge.panelUnit_fits (M := L / boxSum μ r * boxSum μ (k*r))
    hxr hxq he.ge hY
  refine (whole a hL.le hmr (Nat.mul_le_mul_right r (le_max_left 8 k₀)) hm hxq (by positivity)
    hL.le hY' hZ he.le le_rfl hy hz hu).trans (hlevel _ ?_)
  exact (div_le_iff₀ (magnetic_pos hμ r)).mpr (hdecay k (le_max_right 8 k₀) r hr₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
