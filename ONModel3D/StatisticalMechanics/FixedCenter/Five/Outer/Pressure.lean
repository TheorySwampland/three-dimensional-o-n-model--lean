module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Pressure

/-! Identify the three conditional pressure tests with ordinary spin expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange continuous_exchange)
open Large.Plane (localRatio)
open Moderate (planar)
open Moderate.Coupling (Distinct shareWeight shareMean tilted)
open Moderate.Exchange (tableGain tableRatio)
open Split
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]

namespace Table

variable (P : Table N V E) {f g : (V → ℝ) → (V → ℝ) → ℝ}


open Moderate.Closure (continuous_planar)
open Five.Path (gap radial)

theorem pressure_gap (a : ℝ) :
    P.pressure (P.test gap a) =
      Real.log (mean P.H fun η =>
        Real.exp (a * ∑ i, (planar P.a P.b (η i) - planar P.c P.d (η i)))) := by
  refine P.pressure_test a ((continuous_planar _ _).sub (continuous_planar _ _)) ?_
  intro η q z
  exact sum_congr rfl fun i _ => congrArg₂ (· - ·) (P.mix_eq η q z i).1 (P.mix_eq η q z i).2

theorem pressure_radial (a : ℝ) :
    P.pressure (P.test radial a) =
      Real.log (mean P.H fun η =>
        Real.exp (a * ∑ i, four (planar P.a P.b (η i)) (planar P.c P.d (η i)))) := by
  refine P.pressure_test a (Φ := fun τ => four (planar P.a P.b τ) (planar P.c P.d τ)) ?_ ?_
  · have hc := continuous_planar (N := N)
    unfold four
    fun_prop
  intro η q z
  exact sum_congr rfl fun i _ => congrArg₂ four (P.mix_eq η q z i).1 (P.mix_eq η q z i).2

def angular (s : E → ℝ) (d : V → ℝ) :=
  P.gain (plus P.u P.v P.J s) d

theorem angular_cont (s : E → ℝ) : Continuous (P.angular s) := by
  let Q := {P with s := s}
  exact P.gain_cont Q.positive_cont Q.positive_pos

theorem pressure_angular (s : E → ℝ) :
    P.pressure (plus P.u P.v P.J s) = Real.log (mean P.H (localRatio P.a P.b P.u P.v P.J 0 s)) := by
  let Q := {P with s := s}
  rw [pressure,LeeYang.mean,Q.Z_eq.symm]
  rfl

theorem angular_le [DecidableEq V] {D t : ℝ} (hn : Network P.u P.v P.J D)
    (ht : t ≤ 1) (hs : ∀ e, |P.s e| ≤ t) (s : E → ℝ) :
    (∫ η, P.angular s (P.total η) ∂P.γ) ≤
      Real.log (mean P.H (localRatio P.a P.b P.u P.v P.J 0 s)) + D*t^2*Fintype.card V := by
  let Q := {P with s := s}
  rw [← P.pressure_angular]
  exact P.compare hn ht hs Q.positive_cont Q.positive_pos

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer
end
