module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Fold
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Approx

/-! After the endpoint time is fixed, the paired estimate applies
uniformly to the active state of each selected mesh and survives
averaging over the remote block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision Filter
open FirstZero.Orbit (stage)
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Projection (band Proper Close mainAt lead tail scaleReading field fold_bound)

theorem late_at {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {W : Peak.Windows} {S : Stack} {R s ε : ℝ} {k : ℕ}
    (U : Tail) (hn : (U.val : Filter ℕ) ≤ Γ.net) (hf : FitsAt Q (band W R W.pos) S)
    (hr : 10 ≤ R) (hs : Proper k s) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ a in (stage U : Filter Stage),
      Close W a.2 W.r ε (mainAt (ν a.2) z Γ S k R (Projection.X s T) (Projection.Y s T false) a)
        (mainAt (ν a.2) z Γ S k R (lead s) (tail s) a) := by
  have hc := div_pos (Projection.coefficient_pos k)
    (Projection.unit_pos_at Γ (by linarith only [hr] : 0 < R) k)
  filter_upwards [Paired.approx_at U hn hf k (6+2*(k+2))
    (hs.tendsto_X.comp tendsto_natCast_atTop_atTop)
    (hs.tendsto_Y.comp tendsto_natCast_atTop_atTop) (div_pos hε hc)] with T hT
  filter_upwards [probe_clear U W hr W.pos, hT] with a ha ht P N hsites hlen
  rw [mainAt, mainAt, scaleReading, scaleReading, ← mul_sub, abs_mul, abs_of_pos hc,
    ← le_div_iff₀' hc, field, field]
  refine fold_bound (Cloud.cube_prob ..) fun L hL hsup => ht (ha hsites L hsup) ?_
  rw [List.length_append,hL]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed
