module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Snapshot
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Bound

/-! The window controls the tilted exponential of the terminal mean.
For the central mean the same estimate holds after subtracting its
ordinary coupling. -/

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
theorem snapshot_bound (h : Radial.Control G t 1 s i.1) :
    Integrable (charge G t i s) (G.snap s) ∧
    (∫ x, charge G t i s x ∂G.snap s) ≤
      Tilted.mass G t * ∫ x, Window.bound G.β x ∂Window.law G.β 1 s := by
  obtain ⟨hm, hu⟩ := bound G t i h
  obtain ⟨hi, he⟩ := snapshot_le G t i h.size hm
  exact ⟨hi, he.trans hu⟩

def adjusted (s : ℝ) (x : Snapshot N V E) :=
  Real.exp (G.gain t s x) * Real.exp (innerCount G t i s x - G.T x.1 s x.2 true i / s)

theorem adjusted_le (hs : 0 < s) (x : Snapshot N V E) :
    adjusted G t i s x ≤ charge G t i s x :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_iff_le_add.mpr
    (central_le G t i hs x))) (Real.exp_pos _).le

theorem adjusted_bound (h : Radial.Control G t 1 s i.1) :
    Integrable (adjusted G t i s) (G.snap s) ∧
    (∫ x, adjusted G t i s x ∂G.snap s) ≤
      Tilted.mass G t * ∫ x, Window.bound G.β x ∂Window.law G.β 1 s := by
  obtain ⟨hi, hu⟩ := snapshot_bound G t i h
  have hm : Measurable (adjusted G t i s) :=
    (Lifted.measurable_gain G t h.size).exp.mul
      (((continuous_innerCount G t i h.size).sub
        (((continuous_apply i).comp (continuous_radius G s)).div_const s)).rexp.measurable)
  have ha : Integrable (adjusted G t i s) (G.snap s) := by
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hp : 0 < adjusted G t i s x := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [Real.norm_of_nonneg hp.le]
    exact adjusted_le G t i h.size x
  exact ⟨ha, (integral_mono ha hi (adjusted_le G t i h.size)).trans hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end
