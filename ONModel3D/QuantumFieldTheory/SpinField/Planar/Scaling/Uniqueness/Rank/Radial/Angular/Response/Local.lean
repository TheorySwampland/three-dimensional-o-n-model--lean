module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.UniformTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Schwarz
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! A local test only needs the limiting density to be continuous on
its own compact support. The lattice cost controls all error terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [IsFiniteMeasure μ]

theorem local_integrable {S : Set X} (hS : IsCompact S)
    (hf : ContinuousOn f S) (hw : Continuous w) (hs : tsupport w ⊆ S) :
    Integrable (fun x => f x * w x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset (s := S) ?_).mp
  · exact (hf.mul hw.continuousOn).integrableOn_compact hS
  intro x hx
  exact hs (subset_tsupport w (show w x ≠ 0 from fun he => hx (by simp only [he,mul_zero])))

theorem local_square {S : Set X} (hS : IsCompact S)
    (hw : Continuous w) (hs : tsupport w ⊆ S) : MemLp w 2 μ := by
  refine (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr ?_
  simpa only [sq] using local_integrable (μ := μ) hS hw.continuousOn hw hs

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] in
theorem mass_bound {M : ℝ} (hf : MemLp f 2 μ) (hm : cost μ f ≤ M) :
    (∫ x, |f x| ∂μ) ≤ M + μ.real Set.univ := by
  have hi : Integrable (fun x => |f x|) μ := (hf.integrable (by norm_num)).abs
  refine (integral_mono hi (hf.integrable_sq.add (integrable_const 1)) ?_).trans ?_
  · intro x
    change |f x| ≤ (f x)^2 + 1
    nlinarith [sq_nonneg (|f x|-1),sq_abs (f x),sq_nonneg (f x)]
  simp only [Pi.add_apply]
  rw [integral_add hf.integrable_sq (integrable_const 1)]
  simpa only [cost,integral_const,smul_eq_mul,mul_one] using
    add_le_add_left hm (μ.real Set.univ)

theorem uniform_local {M : ℝ}
    (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    {S : Set X} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hw : Continuous w) (hs : tsupport w ⊆ S)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ v, Tested l μ F f v ∧ (∀ x, x ∉ S → v x = 0) ∧
      ∀ᵐ x ∂μ, |w x - v x| < ε) :
    Tested l μ F f w := by
  have hi : Integrable (S.indicator f) μ :=
    (integrable_indicator_iff hS.measurableSet).mpr (hf.integrableOn_compact hS)
  refine uniform hi (fun x hx => not_not.mp fun h => hx (hs (subset_tsupport w h)))
    (local_integrable hS hf hw hs) ⟨M + μ.real Set.univ,?_⟩ ha
  filter_upwards [hF] with i h
  exact ⟨h.1.integrable (by norm_num),mass_bound h.1 h.2,
    h.1.integrable_mul (local_square hS hw hs)⟩

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
