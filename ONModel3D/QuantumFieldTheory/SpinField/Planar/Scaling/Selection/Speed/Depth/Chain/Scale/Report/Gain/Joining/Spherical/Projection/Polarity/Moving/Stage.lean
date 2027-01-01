module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Moving.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Emit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Induct on the actual finite sequence of emitted responses, retaining the action on the feedback coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged)
open Mark (negative)
open Mark.Orbit (polarity push)
open Slot (Local Mass Line)
open Equator.Rigid (normalizedKernel)
open Calibration.High (Supply)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {v : Table.Map X.F.Tone} (t : Calibration.High.Interpret.Stamp X.h X.m.a X.o v)
    {c : κ → Label t.b.lo t.b.hi →₀ ℝ} {r : κ → Mobius.Table.Outside →₀ ℝ}
    (hc : t.b.left = averaged s.system s.orthogonal e c)
    (hr : t.b.right = averaged s.system s.orthogonal e r)
    (hs : Mark.Similar t.L) (hi : Mark.Orbit.Invariant t.b ℝ) (hk : Mark.Keeps t.L negative)

open scoped Ring
open Joint.Change (exterior)
local notation "E" => Mass X.F u
local notation "R" => exterior X.F X.h X.o v
local notation "τ" => (X.m.a*X.F.ratio.val^3)
variable (hiD : ∀ y, (X.gram v)⁻¹ʳ y = t.D y)

variable (x : Mass X.F u) (a a' : Line (κ → ℝ)) (ha : ∀ n, a' n = U s e (a n))

include hc hr hs hi hk hiD

include ha

theorem step_feedback (n : ℕ) (hn : push negative (X.arc n v x + Stream.arc X n v a) =
    X.arc n v (push negative x) + Stream.arc X n v a') :
    V s e (Stream.feedback X v n (x,a)) =
      Stream.feedback X v n (push negative x,a') := by
  rw [Stream.feedback_apply,Stream.feedback_apply,hiD,hiD,inverse s e t.ends hc hr hk t.dual,
    map_add,measured_row X s e t hr hs hi hk,map_smul (push negative),hn,ha]

set_option maxHeartbeats 800000 in
theorem stage (n : ℕ) : push negative (X.arc n v x + Stream.arc X n v a) =
    X.arc n v (push negative x) + Stream.arc X n v a' := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [Supply.arc,Calibration.High.raw,Stream.arc,Calibration.High.renewal,
        Stream.feed,_root_.smul_apply,_root_.zero_apply,smul_zero,add_zero,map_smul]
      rfl
    | succ n =>
      rw [Stream.recurrence,Stream.recurrence,map_add,map_smul,_root_.smul_apply,
        map_smul,advance,_root_.smul_apply]
      congr 1
      rw [Stream.emit,_root_.smul_apply,_root_.smul_apply,map_smul,_root_.sum_apply,
        _root_.sum_apply,map_sum]
      refine congrArg (((τ)⁻¹)^(n+1) • ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Stream.columns,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,_root_.smul_apply,
        _root_.smul_apply,map_smul,advance,column s e t.ends hc,
        step_feedback X s e t hc hr hs hi hk hiD x a a' ha _ (ih _ (by omega))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
