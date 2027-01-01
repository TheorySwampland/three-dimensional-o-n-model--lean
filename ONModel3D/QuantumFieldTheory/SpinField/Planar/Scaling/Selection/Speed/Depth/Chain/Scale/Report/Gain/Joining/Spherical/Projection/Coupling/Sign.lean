module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Rod
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Output

/-! All summands of the measured emission and the direct change of
scale commute with the internal involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    {X : Supply κ Q Δ p d u η}
    (h : Patch.Link M K τ s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    {v : Table.Map X.F.Tone}

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {θ : Wide} {t : Grade.Sample l book θ C A Δ}
    (r : Record X t v)

open Mark (negative)
open Mark.Orbit (push)
open Registration.Arm (Anchor)
open Network.Eliminate (Label averaged)
open scoped Ring

variable {p₀ : ℝ} (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {c : κ → Label book.lo book.hi →₀ ℝ} {c' : κ → Mobius.Table.Outside →₀ ℝ}
    (hc : book.left = averaged sp.system sp.orthogonal e c)
    (hr : book.right = averaged sp.system sp.orthogonal e c')
    (hs : Mark.Similar t.L) (hi : Mark.Orbit.Invariant book ℝ) (hk : Mark.Keeps t.L negative)
    (hd : ∀ w, (X.gram v)⁻¹ʳ w = t.D w)
    (hq : ∀ i, (q i).read = fun g => g.value (Anchor.cell i).pole book t.L t.D F)
    (x : Cell (n*b))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem climb_sign (y : N Graph) :
    Polarity.neg (h.climb x y) = h.climb x (Polarity.neg y) :=
  direct_sign (p := Cell.center) (q := Cell.center) (i := x) (j := Cell.parent h.pos x)
    h.price (Arm.cells h.geometry h.scale.lattice h.scale.pos h.scale.radius h.steps h.pos x) y

include r hc hr hs hi hk hd in
theorem emit_sign (z : E) (a a' : Slot.Line (κ → ℝ))
    (ha : ∀ j, a' j = Polarity.U sp e (a j)) :
    Polarity.neg (Stream.emit X (h.emit x t.δ) v m (z,a)) =
      Stream.emit X (h.emit x t.δ) v m (push negative z,a') := by
  rw [Stream.emit,_root_.smul_apply,map_smul,_root_.smul_apply]
  refine congrArg (_ • ·) ?_
  rw [_root_.sum_apply,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Unroll.emit_sign h sp e r.measured hc,Polarity.feedback X sp e r.stamp hc hr hs hi hk hd _ z a a' ha]

include r hc hr hs hi hk hd hq in
theorem step_sign (y : W) :
    stepAt X h q v t.δ x (spin y) = spin (stepAt X h q v t.δ x y) := by
  let a := h.scan x (q x) t.δ y.2
  let a' := h.scan x (q x) t.δ (Polarity.neg y.2)
  have ha : ∀ j, a' j = Polarity.U sp e (a j) :=
    Polarity.scan sp e r.measured hc hr hk t.right h x (q x) t.δ (fun g => congrFun (hq x) g) y.2
  let z := Band.shift K (Cell.parent h.pos x) x
  let R := Stream.emit X (h.emit x t.δ) v m
  let L := Stream.localMap X z v m
  have hl : push negative (L (y.1.1,a)) = L (push negative y.1.1,a') := by
    change push negative (Acceleration.Shift.move z (X.arc (m+1) v y.1.1 +
      Stream.arc X (m+1) v a)) = Acceleration.Shift.move z (X.arc (m+1) v (push negative y.1.1) +
        Stream.arc X (m+1) v a')
    rw [shift_sign,map_add,Polarity.arc X sp e r.stamp hc hr hs hi hk hd,
      Polarity.stream_arc X sp e r.stamp hc hr hs hi hk hd _ a a' ha]
  have hr' : Polarity.neg (R (y.1.1,a)) = R (push negative y.1.1,a') :=
    emit_sign h r sp e hc hr hs hi hk hd x y.1.1 a a' ha
  change ((L (push negative y.1.1,a'),R (push negative y.1.1,a') + h.climb x (Polarity.neg y.1.2)),
    h.climb x (Polarity.neg y.2)) =
    ((push negative (L (y.1.1,a)),Polarity.neg (R (y.1.1,a) + h.climb x y.1.2)),
      Polarity.neg (h.climb x y.2))
  rw [hl,map_add,hr',climb_sign,climb_sign]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
