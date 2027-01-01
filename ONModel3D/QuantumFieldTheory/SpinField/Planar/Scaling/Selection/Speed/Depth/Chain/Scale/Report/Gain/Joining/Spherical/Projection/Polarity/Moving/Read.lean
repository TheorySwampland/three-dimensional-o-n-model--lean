module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reversal of a measured exterior reading at any realized arc parameter. -/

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

include hs hi hk

set_option maxHeartbeats 700000 in
theorem measured_socket (j : Fin X.F.ends.count) (x : E) :
    let O := X.F.topWord j Frame.unit.2
    let A := Slot.pairing X.h.fit.one X.h.upper η O X.o v
    A (push negative x) = (-1:ℝ)^O.1 * A x := by
  intro O A
  have ht : Tested A := ⟨_,fun _ => rfl⟩
  refine congrFun (Coordinate.atomic X (Coordinate.signed X ht) (ht.mul ((-1:ℝ)^O.1)) ?_) x
  intro w
  have ho := Mark.Book.top_remote X.h.fit X.c j
  have heq : A (Calibration.High.atom X.m.a η w) =
      X.m.a^count O.2 * Mark.view t.L O (t.b.state t.L t.D X.F w.val) :=
    t.socket ho (t.b.socket_plain t.L t.D X.h.fit ho (X.F.topWord_plain j _)) w
  have hf := view_sign hk O (t.b.state t.L t.D X.F w.val)
  have hw : Mark.Orbit.permute negative w.val = w.val := congrArg Subtype.val (Coordinate.turn_neg w)
  rw [Mark.Book.sign_state X.h.fit w.property t.ends t.dual hs hi hk,hw,map_smul,smul_eq_mul] at hf
  rw [Coordinate.atomic_sign,map_smul,smul_eq_mul,heq,mul_left_comm]
  change polarity negative w.val * Mark.view t.L O (t.b.state t.L t.D X.F w.val) =
    (-1:ℝ)^O.1 * Mark.view t.L O (t.b.state t.L t.D X.F w.val) at hf
  rw [hf,mul_left_comm]

include hr in
theorem measured_row (x : E) : U s e ((R) x) = (R) (push negative x) := by
  funext j
  let f (n : Fin X.F.ends.count) :=
    Slot.pairing X.h.fit.one X.h.upper η (X.F.topWord n Frame.unit.2) X.o v
  have hr₀ (y : E) (i : κ) : (R) y i = ∑ n, X.F.ends.left i n * f n y := by
    rw [Joint.Change.exterior_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [U_apply,hr₀]
  rw [← rows s e t.ends hr (fun n => f n x)]
  exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (measured_socket X t hs hi hk n x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
