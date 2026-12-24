module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Scale
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Predict.Gain
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The square norms of the predictions of a window from the half-space and
from a large square at depth `ε R` differ by `O(ε)`,
continuity/scalar-variance/equality.md, (3). The reflections at two parallel
planes give the difference of the planes, and the square replaces the second
plane at a cost `R ^ 3 / M`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory CenterPlane
open Markov (given level lower upper mirror reindex)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

section Probe

variable {A : Set Site} {c : ℝ} {F : SpinConfiguration N → ℝ}

theorem IsProbe.continuous (h : IsProbe A c F) : Continuous F := by
  obtain ⟨I, b, f, hf, he, -⟩ := h
  rw [funext he]
  exact continuous_finsetSum _ fun e hi => continuous_const.mul (hf e hi).1

theorem IsProbe.dependsOn (h : IsProbe A c F) : DependsOn F A := by
  obtain ⟨I, b, f, hf, he, -⟩ := h
  intro σ τ hστ
  rw [he, he]
  refine Finset.sum_congr rfl fun e hi => congrArg (b e * ·) ((hf e hi).2.1 fun x hx => hστ x ?_)
  rcases hx with rfl | hx
  · exact (hf e hi).2.2.2.1
  · rw [Set.mem_singleton_iff.mp hx]
    exact (hf e hi).2.2.2.2

theorem IsProbe.abs_le (h : IsProbe A c F) (σ : SpinConfiguration N) : |F σ| ≤ c := by
  obtain ⟨I, b, f, hf, he, hb⟩ := h
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e hi => ?_).trans hb)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((hf e hi).2.2.1 σ)

theorem IsProbe.enlarge {B : Set Site} (h : IsProbe A c F) (hAB : A ⊆ B) : IsProbe B c F := by
  obtain ⟨I, b, f, hf, he, hb⟩ := h
  exact ⟨I, b, f, fun e hi => ⟨(hf e hi).1, (hf e hi).2.1, (hf e hi).2.2.1,
    hAB (hf e hi).2.2.2.1, hAB (hf e hi).2.2.2.2⟩, he, hb⟩

end Probe

variable {F : SpinConfiguration N → ℝ}

theorem strongly_of_dependsOn (hF : Continuous F) {U : Set Site} (hd : DependsOn F U) :
    StronglyMeasurable[observed N U] F := (measurable_observed hF.measurable hd).stronglyMeasurable

/-- The plane predicts as well as its closed side. -/
theorem gain_upper (hβ : 0 < β) (h : IsPhase β ν) (hF : Continuous F) (n : ℤ)
    (hd : DependsOn F (lower 0 n)) : gain ν F (upper 0 n) = gain ν F (level 0 n) :=
  integral_congr_ae ((Markov.given_upper hβ h 0 n
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
      (strongly_of_dependsOn hF hd)).mono fun σ e => by simp only [e])

/-- The difference of two planes through the reflected readings. -/
theorem gain_level_sub_le (hβ : 0 < β) (h : IsPhase β ν) (hF : Continuous F) {n : ℕ}
    (hd : DependsOn F (lower 0 0)) {t a b : ℝ} (ht : 0 < t)
    (ha : ∫ σ, (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) ^ 2 ∂ν.toMeasure ≤ a * t ^ 2)
    (hb : ∫ σ, F σ ^ 2 ∂ν.toMeasure ≤ b) :
    gain ν F (level 0 0) - gain ν F (level 0 n) ≤ (a + b) / 2 * t := by
  have hL : MemLp F 2 ν.toMeasure := hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsub : lower 0 0 ⊆ lower 0 (n:ℤ) := fun x (hx : x 0 ≤ 0) => hx.trans (Int.natCast_nonneg n)
  have hdn : DependsOn F (lower 0 (n:ℤ)) := hd.mono hsub
  have e0 := Markov.integral_mirror_sq hβ h (i := 0) (c := 0) hL (strongly_of_dependsOn hF hd)
  have en := Markov.integral_mirror_sq hβ h (i := 0) (c := n) hL (strongly_of_dependsOn hF hdn)
  have c0 : Continuous fun σ => F (reindex (mirror 0 0) σ) := hF.comp (reindex (mirror 0 0)).continuous
  have cn : Continuous fun σ => F (reindex (mirror 0 n) σ) := hF.comp (reindex (mirror 0 n)).continuous
  have hi {G : SpinConfiguration N → ℝ} (hG : Continuous G) : Integrable G ν.toMeasure :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have es := integral_sub (f := fun σ => F (reindex (mirror 0 0) σ) * F σ)
    (g := fun σ => F (reindex (mirror 0 n) σ) * F σ) (hi (c0.mul hF)) (hi (cn.mul hF))
  rw [gain, gain, ← e0, ← en, ← es]
  have h1 : ∫ σ, (F (reindex (mirror 0 0) σ) * F σ - F (reindex (mirror 0 n) σ) * F σ) ∂ν.toMeasure ≤
      ∫ σ, ((2 * t)⁻¹ * (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) ^ 2 +
        t / 2 * F σ ^ 2) ∂ν.toMeasure := by
    refine integral_mono (hi ((c0.mul hF).sub (cn.mul hF)))
      (hi ((continuous_const.mul ((c0.sub cn).pow 2)).add (continuous_const.mul (hF.pow 2))))
        fun σ => ?_
    change _ ≤ (2 * t)⁻¹ * (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) ^ 2 +
      t / 2 * F σ ^ 2
    rw [← sub_mul]
    have h2 : (2 * t)⁻¹ * (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) ^ 2 +
        t / 2 * F σ ^ 2 - (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) * F σ =
        (2 * t)⁻¹ * ((F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) - t * F σ) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ (2 * t)⁻¹ * ((F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) -
      t * F σ) ^ 2 := by positivity
    linarith only [h2, h3]
  refine h1.trans ?_
  have ea := integral_add (f := fun σ => (2 * t)⁻¹ *
      (F (reindex (mirror 0 0) σ) - F (reindex (mirror 0 n) σ)) ^ 2) (g := fun σ => t / 2 * F σ ^ 2)
    (hi (continuous_const.mul ((c0.sub cn).pow 2))) (hi (continuous_const.mul (hF.pow 2)))
  rw [ea, integral_const_mul, integral_const_mul]
  have h4 := mul_le_mul_of_nonneg_left ha (show 0 ≤ (2 * t)⁻¹ by positivity)
  have h5 := mul_le_mul_of_nonneg_left hb (show 0 ≤ t / 2 by positivity)
  refine (add_le_add h4 h5).trans_eq ?_
  field_simp

theorem sub_gain_patch (hF : Continuous F) {n : ℕ} {m : ℕ} {c : ℝ} (h : ∫ σ, (given ν (level 0 n) F σ -
    given ν (patch n m) F σ) ^ 2 ∂ν.toMeasure ≤ c) : gain ν F (level 0 n) - gain ν F (patch n m) ≤ c := by
  have hs : patch n m ⊆ level 0 n := fun _ hx => hx.1
  exact (integral_given_sub_sq hF hs).symm.trans_le h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
