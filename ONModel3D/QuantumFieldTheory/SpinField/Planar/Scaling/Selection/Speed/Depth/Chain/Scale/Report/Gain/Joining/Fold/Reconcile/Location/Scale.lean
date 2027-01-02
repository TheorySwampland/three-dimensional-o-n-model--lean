module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Read
import Mathlib.Tactic.Ring

/-! After taking out the normalization of a word, the measured cut radii are exactly the radii of its lower template, upper template and intermediate spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Critical (Spacing)
open Relay.Layout (level)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
    {d r : Spacing} {i n : ℕ} {V : ℕ → Point 2 → Fin 2 → Ω → Direction}

open Flow.Mark.Book (motion)
variable {a : Spacing}

omit [Fintype κ] in
theorem clock_scale (F : Frame κ) {i n l j j' : ℕ} {p : ℤ} (hn : i+l = n)
    (hp : (j':ℤ) = (j:ℤ)+p-((l*F.long:ℕ):ℤ)) :
    Signal.step F j' * Relay.Layout.level F.ratio (Lag.Axis.scale F (0+n*F.long) j) i =
      Flow.step F.period F.period_pos (-p) := by
  rw [show 0+n*F.long = l*F.long+i*F.long by rw [← hn,Nat.add_mul,zero_add,Nat.add_comm],
    Lag.Axis.spread]
  apply Subtype.ext
  change (F.period^j')⁻¹ * (F.period^(l*F.long)/F.period^j)⁻¹ = F.period ^ (-p)
  rw [inv_div,← zpow_natCast,← zpow_natCast,← zpow_natCast,← zpow_neg,
    ← zpow_sub₀ F.period_pos.ne',← zpow_add₀ F.period_pos.ne']
  congr 1
  omega

omit [Fintype κ] in
theorem advance (ha : d * Relay.Layout.level F.ratio r i = a) (k : ℕ) :
    (sphere F d r (i+k)).2.val = a.val * F.ratio.val^k := by
  rw [← ha]
  change d.val * (F.ratio.val^(i+k)*r.val) = (d.val * (F.ratio.val^i*r.val))*F.ratio.val^k
  rw [pow_add]
  ring

omit [Fintype κ] in
theorem base (ha : d * Relay.Layout.level F.ratio r i = a) :
    motion a Frame.unit = sphere F d r i := by
  refine Prod.ext (smul_zero _) (Subtype.ext ?_)
  change a.val * 1 = (d * Relay.Layout.level F.ratio r i).val
  rw [ha,mul_one]

omit [Fintype κ] in
theorem upper (ha : d * Relay.Layout.level F.ratio r i = a) (k : ℕ) :
    motion a (0,F.summit F.ratio k) = sphere F d r (i+1+k) := by
  refine Prod.ext (smul_zero _) (Subtype.ext ?_)
  change a.val * (F.summit F.ratio k).val = _
  rw [F.summit_ratio,show i+1+k=i+(k+1) by omega,advance ha]

omit [Fintype κ] in
theorem middle (ha : d * Relay.Layout.level F.ratio r i = a) (k : ℕ) :
    Book.sphere F.ratio (motion a (0,F.ratio)) k = sphere F d r (i+1+k) := by
  refine Prod.ext (smul_zero _) (Subtype.ext ?_)
  change a.val * F.ratio.val * F.ratio.val^k = _
  rw [show i+1+k=i+(k+1) by omega,advance ha,pow_succ',mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Location
end
