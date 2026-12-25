module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Plane
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Site
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Prediction
import Mathlib.Tactic.Linarith

/-! Given the Gaussian variables, the mean of a pendant is close to a multiple of
the mean of its lattice spin, critical-state/work/moderate.md, section three,
item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub mean_const_mul abs_mean_le sq_mean_le)

variable {N : ℕ+} {β s h κ : ℝ} {k : ℕ} {a b c : Fin N}


theorem abs_drive_le (hh : 0 ≤ h) (g : DyadicTorus k ⊕ DyadicTorus k → ℝ) (x : DyadicTorus k)
    (t : Spin N) : |drive s h a b g x t| ≤
      h + Real.sqrt (2 * s) * (|g (.inl x)| + |g (.inr x)|) := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (abs_value_le a t)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (Real.sqrt_nonneg _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_value_le a t)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_value_le b t)

theorem abs_mean_pendant_sub_le (hh : 0 ≤ h)
    (hκ : ∀ (u : Spin N) (b : Fin N), pull (fun _ => 0) b u = κ * u.val b)
    (g : DyadicTorus k ⊕ DyadicTorus k → ℝ) (x : DyadicTorus k) :
    |mean (lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h) (axes a b) s g)
        (fun σ => (σ (.inr x)).val b) -
      κ * mean (lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h) (axes a b) s g)
        (site b x)| ≤ 6 * (h + Real.sqrt (2 * s) * (|g (.inl x)| + |g (.inr x)|)) := by
  rw [lift_eq]
  have hA := Large.Response.continuous_action (N := N) β (dyadicProjection k)
  have hψ (x : DyadicTorus k) : Continuous (drive (N := N) s h a b g x) :=
    continuous_drive s h g x
  have hH := continuous_attach hA hψ
  have h1 := mean_attach (G := fun _ => 1) hA hψ continuous_const x b
  simp only [one_mul] at h1
  have hc : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      pull (drive s h a b g x) b (σ (.inl x)) :=
    (continuous_pull (hψ x) b).comp (continuous_apply (Sum.inl x))
  have h2 := mean_sub (attach (Large.action β (dyadicProjection k)) (drive s h a b g)) hc
    ((continuous_site b x).const_mul κ) hH
  rw [mean_const_mul] at h2
  rw [h1, ← h2]
  refine abs_mean_le hH (hc.sub ((continuous_site b x).const_mul κ)) fun σ => ?_
  change |pull (drive s h a b g x) b (σ (.inl x)) - κ * (σ (.inl x)).val b| ≤ _
  rw [← hκ]
  exact abs_pull_sub_le (hψ x) (abs_drive_le hh g x) _

/-- The planar anisotropy of a pendant given the Gaussian variables. -/
theorem mean_lift_le (hβ : 0 ≤ β) (hca : c ≠ a) (hcb : c ≠ b) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hκ1 : |κ| ≤ 1) (hκ : ∀ (u : Spin N) (b : Fin N), pull (fun _ => 0) b u = κ * u.val b)
    (K : DyadicTorus k → DyadicTorus k → ℝ) (g : DyadicTorus k ⊕ DyadicTorus k → ℝ)
    (x : DyadicTorus k) :
    mean (lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h) (axes a b) s g)
        (fun σ => (σ (.inr x)).val b ^ 2 - (σ (.inr x)).val c ^ 2) ≤
      4 * gap K (fun y => mean (lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h)
        (axes a b) s g) (site b y)) x ^ 2 +
      4 * mean (lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h) (axes a b) s g)
        (fun σ => (κ * ∑ y, K x y * site b y σ) ^ 2) +
      (216 * h ^ 2 + 432 * s * (g (.inl x) ^ 2 + g (.inr x) ^ 2)) := by
  have hH := continuous_lift (s := s)
    (continuous_pendantAction (N := N) β (dyadicProjection k) a b 0 h) (continuous_axes a b) g
  set L := lift (pendantAction (N := N) β (dyadicProjection k) a b 0 h) (axes a b) s g
  have h1 : mean L (fun σ => (σ (.inr x)).val b ^ 2 - (σ (.inr x)).val c ^ 2) ≤
      mean L (fun σ => (σ (.inr x)).val b) ^ 2 := mean_lift_difference_le β _ s h hβ hca hcb g x
  have h2 : |mean L (fun σ => (σ (.inr x)).val b) - κ * mean L (site b x)| ≤ _ :=
    abs_mean_pendant_sub_le hh hκ g x
  have hc : Continuous fun σ : Vertex (DyadicTorus k) → Spin N => ∑ y, K x y * site b y σ :=
    continuous_finsetSum _ fun y _ => (continuous_site b y).const_mul _
  have h3 := sq_mean_le hH (hc.const_mul κ)
  rw [mean_const_mul, mean_combination hH Finset.univ (K x) (continuous_site b)] at h3
  set d := mean L fun σ => (σ (.inr x)).val b
  set m := fun y => mean L (site b y)
  set q := ∑ y, K x y * m y
  have h4 : m x = gap K m x + q := by rw [gap, sub_add_cancel]
  change |d - κ * m x| ≤ _ at h2
  rw [h4] at h2
  set r := Real.sqrt (2 * s)
  have hr : r ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  have h5 : κ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one κ).mpr hκ1
  set v := gap K m x
  have h6 : (κ * v) ^ 2 ≤ v ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) h5
  have h7 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  have h8 : (h + r * (|g (.inl x)| + |g (.inr x)|)) ^ 2 ≤
      3 * h ^ 2 + 3 * r ^ 2 * (g (.inl x) ^ 2 + g (.inr x) ^ 2) := by
    rw [← sq_abs (g (.inl x)), ← sq_abs (g (.inr x))]
    set A := |g (.inl x)|
    set B := |g (.inr x)|
    nlinarith [sq_nonneg (h - r * A), sq_nonneg (h - r * B), sq_nonneg (r * A - r * B)]
  rw [hr] at h8
  have h9 : d ^ 2 ≤ 2 * (d - κ * (v + q)) ^ 2 + 4 * (κ * v) ^ 2 + 4 * (κ * q) ^ 2 := by
    nlinarith [sq_nonneg (d - 2 * (κ * (v + q))), sq_nonneg (κ * v - κ * q)]
  rw [mul_pow] at h7
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
