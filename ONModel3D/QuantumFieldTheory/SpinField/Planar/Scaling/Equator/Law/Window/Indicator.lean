module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Uniform
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A late exceptional set that cannot accumulate on any fixed law is
controlled by a continuous nonnegative reading vanishing on fixed laws.
Use the same distance as in the fixed-field visit estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X]
  {Y : ℝ → X} {K F : Set X} {A : Set ℝ}

def Avoids (Y : ℝ → X) (F : Set X) (A : Set ℝ) : Prop :=
  ∀ {t : ℕ → ℝ} {P : X}, P ∈ F → Tendsto t atTop atTop →
    Tendsto (Y ∘ t) atTop (𝓝 P) → ∀ᶠ i in atTop, t i ∉ A

theorem continuous_majorant (h : Trajectory Y K) (g : Peak.Gauge F)
    (ha : Avoids Y F A) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ P ∈ F, g P = 0) ∧
      ∀ᶠ t in atTop, A.indicator (fun _ => (1 : ℝ)) t ≤ g (Y t) := by
  let d := g.dist
  have hpos : ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, t ∈ A → b ≤ d (Y t) := by
    by_contra! hb
    obtain ⟨ε, _, hε, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose t ht htA hsmall using fun n => frequently_atTop.mp (hb (ε n) (hε n)) (n : ℝ)
    have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    obtain ⟨P, _, k, hk, hY⟩ := h.extract ht'
    have hzero : Tendsto (d ∘ Y ∘ t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => g.nonneg _) (fun n => (hsmall n).le)
    have hP := (g.zero P).mp (tendsto_nhds_unique ((g.continuous.tendsto P).comp hY)
      (hzero.comp hk.tendsto_atTop))
    obtain ⟨j, hj⟩ := (ha hP (ht'.comp hk.tendsto_atTop) hY).exists
    exact hj (htA _)
  obtain ⟨b, hb, he⟩ := hpos
  refine ⟨fun P => d P / b, g.continuous.div_const _, fun P hP => ?_, ?_⟩
  · exact (congrArg (· / b) ((g.zero P).mpr hP)).trans
      (zero_div _)
  · filter_upwards [he] with t ht
    by_cases hm : t ∈ A
    · rw [indicator_of_mem hm]
      exact (one_le_div hb).mpr (ht hm)
    · rw [indicator_of_notMem hm]
      exact div_nonneg (g.nonneg _) hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
