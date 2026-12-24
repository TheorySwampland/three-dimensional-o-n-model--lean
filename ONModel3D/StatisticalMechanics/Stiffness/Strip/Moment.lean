module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Measurable
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quench
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The moments of the balanced potential are bounded, uniformly in the scale and in
the source, because the two coefficients are at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ}

/-- An expectation of a function of the environment. -/
theorem integral_env {f : SpinConfiguration N → ℝ} (hf : Measurable f)
    (h : ∀ σ, f (cover E σ) = f σ) :
    ∫ η, f η ∂(shade E ν).toMeasure = ∫ σ, f σ ∂ν.toMeasure :=
  (Color.integral_shade E ν hf.aestronglyMeasurable).trans (integral_congr_ae (.of_forall h))

/-- The potentials have bounded moments also under the law of the environment. -/
theorem exists_bulk_moment (hβ : 0 ≤ β) (h : Compact.Moments β E ν) (L q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L R Q g → ∀ x,
      Integrable (fun η => |bulk β E R Q g x η| ^ q) (shade E ν).toMeasure ∧
        ∫ η, |bulk β E R Q g x η| ^ q ∂(shade E ν).toMeasure ≤ C := by
  obtain ⟨C, hC⟩ := h L q
  refine ⟨max C 0, le_max_right _ _, fun R hR Q g hg x => ?_⟩
  have hm : Measurable fun η => |bulk β E R Q g x η| ^ q := (measurable_bulk hβ E R Q g x).abs.pow_const q
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable (((∑ y ∈ Q, |g y|) / (R:ℝ) ^ 2) ^ q)
    (.of_forall fun η => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_bulk_le hβ E R Q g x η) q
  · rw [integral_env hm fun σ => by rw [bulk_cover]]
    exact (hC R hR Q g hg x).2.2.trans (le_max_left _ _)

theorem source_box {g : Site → ℝ} (hg : ∀ x, |g x| ≤ 1) (R : ℕ) : Source L R (box (L * R)) g :=
  ⟨subset_rfl, hg⟩

theorem source_one (R : ℕ) : Source L R (box (L * R)) 1 :=
  source_box (fun _ => by simp) R

theorem hasMoments (hβ : 0 ≤ β) (hn : 1 ≤ n) (h : Compact.Moments β E ν) :
    HasMoments β E ν n c d₀ L := by
  intro q
  obtain ⟨C, hC, h1⟩ := exists_bulk_moment hβ h L q
  refine ⟨2 ^ (q - 1) * (C + C), fun R hR g hg x => ?_⟩
  obtain ⟨i1, b1⟩ := h1 R hR _ g (source_box hg R) x
  obtain ⟨i2, b2⟩ := h1 R hR _ 1 (source_one R) x
  have hi := (i1.add i2).const_mul (2 ^ (q - 1) : ℝ)
  have hp (η : SpinConfiguration N) : |balanced β E n c d₀ L R g x η| ^ q ≤ 2 ^ (q - 1) *
      (|bulk β E R (box (L * R)) g x η| ^ q + |bulk β E R (box (L * R)) 1 x η| ^ q) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_balanced_le hβ E n c d₀ L R hg x η) q).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
  have hm : Measurable fun η => |balanced β E n c d₀ L R g x η| ^ q :=
    (measurable_balanced hβ E hn c d₀ L R g x).abs.pow_const q
  have h0 := hi.mono' hm.aestronglyMeasurable (.of_forall fun η => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp η)
  refine ⟨h0, (integral_mono h0 hi hp).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2]
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
