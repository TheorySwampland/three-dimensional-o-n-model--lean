module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Fold
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Approx

/-! First choose the endpoint time. On the selected tail, the
approximation then holds simultaneously for every probe word and
remains valid after sampling the remote block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Budget BudgetAt Fits FitsAt)
open Projection (band Proper Close main mainAt X Y lead tail scaleReading field fold_bound)

theorem late_at {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    {W : Peak.Windows} {S : Stack} {R s ε : ℝ} {k : ℕ}
    (U : Tail) (hn : (U.val : Filter ℕ) ≤ Γ.net) (hf : FitsAt Q (band W R W.pos) S)
    (hr : 10 ≤ R) (hs : Proper k s) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ a in (stage U : Filter Stage),
      Close W a.2 W.r ε (mainAt ν z Γ S k R (X s T) (Y s T false) a)
        (mainAt ν z Γ S k R (lead s) (tail s) a) := by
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

theorem late {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ}
    {W : Peak.Windows} {S : Stack} {R s ε : ℝ} {k : ℕ}
    (U : Tail) (hf : Fits Q (band W R W.pos) S) (hr : 10 ≤ R) (hs : Proper k s) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ a in (stage U : Filter Stage),
      Close W a.2 W.r ε (main ν z Δ S k R (X s T) (Y s T false) a)
        (main ν z Δ S k R (lead s) (tail s) a) := by
  simpa only [Projection.main_power] using
    late_at (Γ := Ring.homogeneous Δ) (Q := Q.general) U U.property hf.general hr hs hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed
