module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact source far enough inside the right half-space
has every ray strictly on the positive side of the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

variable {F : Point 2 → ℝ} {d R A θ φ : ℝ} {p : Plane}

structure Interior (F : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F
  nonneg : ∀ x, 0 ≤ F x
  away : ∀ x, F x ≠ 0 → 1 ≤ x 2

theorem extent (h : HasCompactSupport F) :
    ∃ R > (0:ℝ), ∀ x, F x ≠ 0 → radius x ≤ R := by
  obtain ⟨B,hB⟩ := h.isCompact.exists_bound_of_continuousOn Collision.radius_continuous.continuousOn
  refine ⟨max B 1,one_pos.trans_le (le_max_right _ _),fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hB x (subset_tsupport _ hx)).trans (le_max_left _ _))

theorem upper {d : ℝ} (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hn : ∀ x, 0 ≤ F x) : ∃ A > (0:ℝ), Upper d A F := by
  have hq : Continuous fun x => F x / Sphere.weight d x :=
    hs.continuous.div (Sphere.smooth_weight _).continuous fun x => (Sphere.weight_pos d x).ne'
  obtain ⟨A,hA⟩ := hc.isCompact.exists_bound_of_continuousOn hq.continuousOn
  have ha := one_pos.trans_le (le_max_right A 1)
  refine ⟨_,ha,hs.contDiffOn,hn,fun x => ?_⟩
  by_cases hx : F x = 0
  · rw [hx]
    exact (mul_pos ha (Sphere.weight_pos d x)).le
  exact (div_le_iff₀ (Sphere.weight_pos d x)).mp
    ((le_abs_self _).trans ((hA x (subset_tsupport _ hx)).trans (le_max_left _ _)))

theorem turn_bound (θ φ : ℝ) (p : Plane) :
    dist (leafPoint θ p) (leafPoint φ p) ≤ |θ-φ| * ‖p‖ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  fin_cases i
  · change |leafPoint θ p 0 - leafPoint φ p 0| ≤ _
    rw [leafPoint_zero,leafPoint_zero,← sub_mul,abs_mul]
    exact mul_le_mul (abs_sin_sub_sin_le _ _) (PiLp.norm_apply_le p 1) (abs_nonneg _) (abs_nonneg _)
  · change |leafPoint θ p 1 - leafPoint φ p 1| ≤ _
    have he (s : ℝ) : leafPoint s p 1 = p 0 := (tiltMatrix_one s _).trans (event_symm_one _ _)
    rw [he,he,sub_self,abs_zero]
    positivity
  · change |leafPoint θ p 2 - leafPoint φ p 2| ≤ _
    rw [leafPoint_two,leafPoint_two,← sub_mul,abs_mul]
    exact mul_le_mul (abs_cos_sub_cos_le _ _) (PiLp.norm_apply_le p 1) (abs_nonneg _) (abs_nonneg _)

namespace Interior

variable (h : Interior F)
include h

theorem point (hθ : leaf 1 F θ p ≠ 0) : 1 ≤ p 1 := by
  have hp : 0 < p 1 := by
    by_contra! hn
    exact hθ (by simp [leaf,smoothTransition.zero_of_nonpos hn])
  have hx := h.away _ (right_ne_zero_of_mul hθ)
  rw [leafPoint_two] at hx
  exact hx.trans (mul_le_of_le_one_left hp.le (cos_le_one θ))

theorem inside (θ : ℝ) : ∀ p ∈ tsupport (leaf 1 F θ), 0 < p 1 := by
  have hc : tsupport (leaf 1 F θ) ⊆ {p : Plane | 1 ≤ p 1} :=
    closure_minimal (fun _ hp => h.point hp) (isClosed_le continuous_const (by fun_prop))
  exact fun _ hp => one_pos.trans_le (hc hp)

theorem leaf_eventually (θ : ℝ) (hθ : θ ∈ Ioo 0 π) (p : Plane) (hF : Upper d A F) :
    ∀ᶠ n in atTop, leaf n (hF.cut n) θ p = leaf 1 F θ p := by
  by_cases hf : F (leafPoint θ p) = 0
  · exact .of_forall fun n => by simp [leaf,Upper.cut_apply,hf]
  rcases le_or_gt (p 1) 0 with hp|hp
  · exact .of_forall fun n => by
      simp only [leaf,Nat.cast_one,one_mul,smoothTransition.zero_of_nonpos hp,
        smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hp),
        mul_zero,zero_mul]
  have hs := h.away _ hf
  rw [leafPoint_two] at hs
  have ha := hs.trans (mul_le_of_le_one_left hp.le (cos_le_one θ))
  have he : leafPoint θ p ∈ future := by
    change 0 < leafPoint θ p 0
    rw [leafPoint_zero]
    exact mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) hp
  filter_upwards [curb_eventually he,(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually_ge_atTop 1]
    with n hn hm
  rw [leaf,leaf,Upper.cut_apply,hn,mul_one,Nat.cast_one,one_mul,
    smoothTransition.one_of_one_le hm,smoothTransition.one_of_one_le ha]

end Interior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
