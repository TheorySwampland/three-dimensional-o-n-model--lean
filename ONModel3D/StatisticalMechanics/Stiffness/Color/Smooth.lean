module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Convex
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Joint
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The marked kernel of the infinite volume is continuous in every positive
amplitude, for every environment. After division by the amplitude at its first
site it is continuously differentiable in this amplitude, with the derivative
of the marked expansion, continuity/scalar-variance/transport.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function Set
open Directional (adjacent)
open FixedCenter.Large.Wick (path)
open Mark (mass mass_pos pin)
open scoped Topology

variable {β s : ℝ} {a : Site → ℝ} {Λ : Finset Site} {x y z : Site}

/-- The relative change of the partition function in the amplitude at one site. -/
def relative (β s : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp ((t - a x) * torque β s a x ω) ∂(Frozen.law β s a).toMeasure

theorem relative_pos (β s : ℝ) (a : Site → ℝ) (x : Site) (t : ℝ) : 0 < relative β s a x t :=
  integral_exp_pos (integrable_law β s a (continuous_const.mul (continuous_torque β s a x)).rexp)

theorem continuous_relative (β s : ℝ) (a : Site → ℝ) (x : Site) : Continuous (relative β s a x) := by
  have := continuous_parametric_integral_of_continuous (μ := (Frozen.law β s a).toMeasure)
    (s := Set.univ) (f := fun t ω => Real.exp ((t - a x) * torque β s a x ω))
    (((continuous_fst.sub continuous_const).mul
      ((continuous_torque β s a x).comp continuous_snd)).rexp) isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this

theorem within_update (hx : x ∈ Λ) (a : Site → ℝ) (t : ℝ) :
    within Λ (update a x t) = update (within Λ a) ⟨x, hx⟩ t := by
  funext j
  by_cases hj : j = ⟨x, hx⟩
  · subst hj
    simp [within]
  · have hn : j.val ≠ x := fun h => hj (Subtype.ext h)
    rw [update_of_ne hj, within, update_of_ne hn, within]

theorem outer_update (hx : x ∈ Λ) (β s : ℝ) (a : Site → ℝ) (t : ℝ) :
    outer β s Λ (update a x t) = outer β s Λ a := by
  funext i
  refine congrArg (s + ·) (Finset.sum_congr rfl fun w hw => ?_)
  rw [update_of_ne]
  rintro rfl
  exact (Finset.mem_sdiff.mp hw).2 hx

/-- The relative partition function in a box. -/
theorem mass_ratio (hx : x ∈ Λ) (β s : ℝ) (a : Site → ℝ) (t : ℝ) :
    mass (inner β Λ) (outer β s Λ a) (update (within Λ a) ⟨x, hx⟩ t) /
      mass (inner β Λ) (outer β s Λ a) (within Λ a) =
        plusBox β s a Λ fun ω => Real.exp ((t - a x) * torque β s a x ω) := by
  have h1 := partition_eq β s Λ a fun _ => true
  have h2 := partition_eq β s Λ (update a x t) fun _ => true
  rw [tinted_true] at h1 h2
  rw [outer_update hx, within_update hx] at h2
  have hc : (2:ℝ) ^ Fintype.card ↥Λ ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ hc, ← h1, ← h2, plusBox, Frozen.plus, Frozen.sample_eq,
    Frozen.partition]
  refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
  rw [energy_update hx, Real.exp_add, mul_comm]

theorem tendsto_mass_ratio (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (x : Site) (t : ℝ) :
    Tendsto (fun Λ => plusBox β s a Λ fun ω => Real.exp ((t - a x) * torque β s a x ω)) atTop
      (𝓝 (relative β s a x t)) :=
  tendsto_plusBox hβ ha s (continuous_const.mul (continuous_torque β s a x)).rexp

/-- The kernel times the partition function is convex in each amplitude. -/
theorem convexOn_kernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y z : Site) :
    ConvexOn ℝ (Ici 0) fun t => kernel β s (update a z t) x y * relative β s a z t := by
  let F (Λ : Finset Site) (t : ℝ) : ℝ := boxKernel β s Λ (update a z t) x y *
    plusBox β s a Λ fun ω => Real.exp ((t - a z) * torque β s a z ω)
  have hF (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : Tendsto (fun Λ => F Λ t) atTop
      (𝓝 (kernel β s (update a z t) x y * relative β s a z t)) :=
    (tendsto_boxKernel hβ hs (update_nonneg ha ht) x y).mul (tendsto_mass_ratio hβ ha s z t)
  have hc : ∀ᶠ Λ in atTop, ConvexOn ℝ (Ici 0) (F Λ) := by
    filter_upwards [eventually_ge_atTop {x, y, z}] with Λ hΛ
    have hx : x ∈ Λ := hΛ (by simp)
    have hy : y ∈ Λ := hΛ (by simp)
    have hz : z ∈ Λ := hΛ (by simp)
    have hm := mass_pos (J := inner β Λ) (ℓ := outer β s Λ a) (within Λ a)
    have hg := (grows_marked (inner_symm β Λ) (inner_nonneg hβ) (inner_self β)
      (outer_nonneg hβ hs ha) ⟨z, hz⟩ ⟨y, hy⟩ ⟨x, hx⟩).convex (within Λ a) fun i => ha i
    refine (hg.smul (inv_nonneg.mpr hm.le)).congr fun t _ => ?_
    simp only [F, smul_eq_mul]
    rw [← mass_ratio hz, boxKernel_in β s _ hx hy, outer_update hz, within_update hz,
      Mark.kernel_eq_path]
    have hm' := (mass_pos (J := inner β Λ) (ℓ := outer β s Λ a)
      (update (within Λ a) ⟨z, hz⟩ t)).ne'
    have hm0 := hm.ne'
    field_simp
  refine ⟨convex_Ici 0, fun t ht u hu c d hc0 hd0 hcd => ?_⟩
  refine le_of_tendsto_of_tendsto (hF _ ((convex_Ici (0:ℝ)) ht hu hc0 hd0 hcd))
    (((hF t ht).const_mul c).add ((hF u hu).const_mul d)) ?_
  filter_upwards [hc] with Λ h
  exact h.2 ht hu hc0 hd0 hcd

/-- The kernel is continuous in every positive amplitude. -/
theorem continuousOn_kernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y z : Site) :
    ContinuousOn (fun t => kernel β s (update a z t) x y) (Ioi 0) := by
  have h := ((convexOn_kernel hβ hs ha x y z).subset Ioi_subset_Ici_self
    (convex_Ioi 0)).continuousOn isOpen_Ioi
  refine (h.div (continuous_relative β s a z).continuousOn
    fun t _ => (relative_pos β s a z t).ne').congr fun t _ => ?_
  exact (mul_div_cancel_right₀ _ (relative_pos β s a z t).ne').symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
