module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-point function of the signs vanishes with the amplitude at one of its two
sites and is at most a multiple of it, for every environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter Function
open Color
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {β : ℝ} {a : Site → ℝ} {x y : Site}

theorem correlation_zero (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hx : a x = 0) (h : y ≠ x) :
    correlation β 0 a x y = 0 := by
  refine tendsto_nhds_unique (tendsto_plusBox hβ ha 0 (continuous_pair x y))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hm : x ∈ Λ := hΛ (by simp)
  have hm' : y ∈ Λ := hΛ (by simp)
  have hne : (⟨y, hm'⟩ : ↥Λ) ≠ ⟨x, hm⟩ := fun e => h (congrArg Subtype.val e)
  rw [plusBox_pair hm hm', Mark.signMean, Mark.signSum_zero (i := ⟨x, hm⟩) (fun u => ?_) hx, zero_div]
  rw [word_add, word_add, word_single, word_single, word_single, word_single]
  simp [Pi.mulSingle_eq_of_ne hne]

/-- The two-point function is at most a multiple of the amplitude at a site. -/
theorem correlation_le_amplitude (hβ : 0 ≤ β) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (h : y ≠ x) :
    correlation β 0 a x y ≤ 6 * β * a x := by
  have ha0 (z) := (ha z).1
  let f (t : ℝ) := correlation β 0 (update a x t) x y
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (0 * magnet β 0 (update a x t) y +
      β * ∑ z ∈ adjacent x, update a x t z * correlation β 0 (update a x t) z y -
        correlation β 0 (update a x t) x y * force β 0 (update a x t) x) t := by
    have h := hasDerivAt_correlation hβ (Color.update_nonneg ha0 ht.le) 0 (a := update a x t) (x := x)
      (by simpa using ht) y
    simpa only [update_idem, update_self] using h
  have hle (t : ℝ) (ht : 0 < t) : 0 * magnet β 0 (update a x t) y +
      β * ∑ z ∈ adjacent x, update a x t z * correlation β 0 (update a x t) z y -
        correlation β 0 (update a x t) x y * force β 0 (update a x t) x ≤ 6 * β := by
    have hn := Color.update_nonneg (x := x) ha0 ht.le
    have h1 := mul_nonneg (correlation_nonneg hβ le_rfl hn x y) (force_nonneg hβ le_rfl hn x)
    have h2 : ∑ z ∈ adjacent x, update a x t z * correlation β 0 (update a x t) z y ≤ 6 := by
      refine (Finset.sum_le_sum fun z hz => ?_).trans (sum_adjacent_le (fun z => (ha z).2) x)
      have hz' : z ≠ x := by
        rintro rfl
        exact Directional.not_adjacent _ hz
      rw [update_of_ne hz']
      exact mul_le_of_le_one_right (ha0 z) (correlation_le_one β 0 _ z y)
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    linarith
  have hm := (convex_Ici (0:ℝ)).image_sub_le_mul_sub_of_deriv_le (f := f)
    (continuousOn_law hβ ha0 0 x (continuous_pair x y))
    (fun t ht => by
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt)
    (C := 6 * β) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hd t ht).deriv]
      exact hle t ht) 0 (Set.self_mem_Ici) (a x) (ha0 x) (ha0 x)
  have h0 : f 0 = 0 := correlation_zero hβ (Color.update_nonneg ha0 le_rfl) (update_self _ _ _) h
  have h1 : f (a x) = correlation β 0 a x y := by simp only [f, update_eq_self]
  rwa [h0, h1, sub_zero, sub_zero] at hm

theorem covariance_le_amplitude (hβ : 0 ≤ β) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (h : y ≠ x) :
    covariance β 0 a x y ≤ 6 * β * a x :=
  (sub_le_self _ (mul_nonneg (magnet_nonneg hβ le_rfl (fun z => (ha z).1) x)
    (magnet_nonneg hβ le_rfl (fun z => (ha z).1) y))).trans (correlation_le_amplitude hβ ha h)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
