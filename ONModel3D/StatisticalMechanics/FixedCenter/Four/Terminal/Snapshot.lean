module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Continuity

/-! Transfer the exponential count estimate through the one-node map
to the snapshot law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

variable [DecidableEq V] [DecidableEq E]

theorem charge_pos (s : ℝ) (x : Snapshot N V E) : 0 < charge G t i s x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem charge_le_moment (hs : 0 < s) (ω : World N V E 1) :
    charge G t i s (now ω 1) ≤ moment G t i s ω := by
  rw [moment_eq G t i hs, Lifted.path_one]
  exact charge_le G t i hs _

theorem snapshot_le (hs : 0 < s) (hi : Integrable (moment G t i s) (G.law 1 s)) :
    Integrable (charge G t i s) (G.snap s) ∧
    (∫ x, charge G t i s x ∂G.snap s) ≤ ∫ ω, moment G t i s ω ∂G.law 1 s := by
  have hp := Lifted.now_one G hs
  have hm := measurable_charge G t i hs
  have hc : Integrable (fun ω => charge G t i s (now ω 1)) (G.law 1 s) := by
    refine hi.mono' (hm.comp hp.measurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (charge_pos G t i s _).le]
    exact charge_le_moment G t i hs ω
  refine ⟨(hp.integrable_comp hm.aestronglyMeasurable).mp hc, ?_⟩
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_mono hc hi (charge_le_moment G t i hs)

theorem snapshot (hs : 0 < s)
    (hi : Integrable (fun ω => Window.weight G t i.1 (scale i.2) (G.path s ω)) (G.law 1 s)) :
    Integrable (charge G t i s) (G.snap s) ∧
    (∫ x, charge G t i s x ∂G.snap s) ≤
      ‖∫ ω, Window.weight G t i.1 (scale i.2) (G.path s ω) ∂G.law 1 s‖ := by
  obtain ⟨hm, he⟩ := expectation G t i hs hi
  obtain ⟨ha, hb⟩ := snapshot_le G t i hs hm
  rw [← he, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨ha, hb.trans (le_abs_self _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
