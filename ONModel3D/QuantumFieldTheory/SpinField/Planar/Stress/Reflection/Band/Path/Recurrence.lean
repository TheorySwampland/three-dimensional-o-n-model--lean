module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Disk.Average

/-! The marked partition is subharmonic under one-edge motion, with equality for a single pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

open StatisticalMechanics MeasureTheory
open Construction.WallGate

variable {Ω S T : Finset Site} {M : Model Ω S T} {p : Node Ω → ℝ}

variable {J : Bond Ω → ℝ} {x z : Node Ω} {l : Requests Ω}

theorem source_le_action (M : Model Ω S T) (hl : (graph M).LoopFree J) (hJ : 0 ≤ J)
    (hx : x ≠ z) (l : Requests Ω) (hp : Legal S T p) :
    source M J x z l p ≤ action S T p x (step M J x z l) := by
  let F := (graph M).advance J x z l
  have hF : Continuous F := (graph M).continuous_advance _ _ _ _
  have hh := avg_mono hp ((graph M).continuous_marked J x z l) (continuous_sweep x F hF)
    (fun _ hu _ => (graph M).marked_le hl hJ hx l hu)
  rw [avg_update S T p x F hF] at hh
  exact hh

theorem source_eq_action (M : Model Ω S T) (hl : (graph M).LoopFree J)
    (hx : x ≠ z) (p : Node Ω → ℝ) :
    source M J x z [] p = action S T p x (step M J x z []) := by
  let F := (graph M).advance J x z []
  have he : (graph M).marked J x z [] =
      fun u => u x * ∫ t in (0 : ℝ)..u x, F (Function.update u x t) :=
    funext ((graph M).marked_eq hl hx)
  rw [source, he, avg_update S T p x F ((graph M).continuous_advance _ _ _ _)]
  rfl

def doubled (J : Bond Ω → ℝ) (e : Bond Ω) : ℝ := 2 * J e

theorem loopFree_double (M : Model Ω S T) : (graph M).LoopFree (doubled (rate M)) := by
  intro e he
  rw [doubled, loopFree M e he, mul_zero]

theorem reduce_error (M : Model Ω S T) (hx : x ≠ z)
    (hp : Legal S T p) {c d : ℝ}
    (h : ∀ y q, Legal S T q →
      source M (rate M) y z l q ≤ c * source M (rate M) y z [] q +
        (2*d) * source M (doubled (rate M)) y z [] q) :
    source M (rate M) x z l p ≤ c * source M (rate M) x z [] p +
      d * source M (doubled (rate M)) x z [] p := by
  rw [source_eq_action M (loopFree M) hx, source_eq_action M (loopFree_double M) hx,
    ← action_linear S T p x (continuous_step M (rate M) x z [])
      (continuous_step M (doubled (rate M)) x z [])]
  refine (source_le_action M (loopFree M) (rate_nonneg M) hx l hp).trans
    (action_mono hp x (continuous_step M _ _ _ _) ?_ ?_)
  · exact (continuous_const.mul (continuous_step M _ _ _ _)).add
      (continuous_const.mul (continuous_step M _ _ _ _))
  · exact fun q hq => step_compare (c := c) (d := d) M (rate_nonneg M) x z l q
      (fun y => h y q hq)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
