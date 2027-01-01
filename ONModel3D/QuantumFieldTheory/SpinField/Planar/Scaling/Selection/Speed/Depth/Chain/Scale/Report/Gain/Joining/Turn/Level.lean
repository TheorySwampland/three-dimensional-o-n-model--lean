module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Coupling
import Mathlib.Tactic.FieldSimp

/-! Identify every matrix on the analytic ladder by its real unmarked emission, insertion of a shell, and real reading. This avoids an assumption of symmetry on the sampled table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Critical
open Eliminate (low bandTurn bandTurn_mul)
open Letter.Packet.Field.Annulus.Symmetry (action)
open Coordinate (chart)
open Experiment.Price (rotate rotate_apply)
open Calibration.High.Interpret (Stamp)
open Slot (Room)
open Joint.Change (exterior exterior_apply)
open scoped RealInnerProductSpace

variable [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {γ a : ℝ} {h : Room F u η γ} {o : F.Tables} {v : Table.Map F.Tone}
    (c : Slot.Placement F u)
    (t : Stamp h a o v)
    (b : Mark.Book κ) (he : F.ends = b.ends)
    (hf : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (hr : Mark.Group.Band.Covariant sp e (b.rear ℝ Frame.unit))
local notation "V" => (κ → ℝ)
local notation "R" => exterior F h o v
local notation "W" => low Q Δ p
local notation "ρ" => bandTurn sp.system sp.orthogonal
local notation "O" => F.put o η.width v
local notation "Φ" => Flow.value F.cost F.period_pos O η.width

open Letter.Period.Magnetic.Initial.Place (Invariant)
open Calibration.High (table adjust)
open Slot (Block atLevel ladders bridge)
open scoped Ring

open Filter
open Slot (atLevel_entry)
open Calibration.High (weight)
open scoped Topology
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (hl : ∀ n i j, entry i j (atLevel n (ladders o η v)) =
       F.rung n * bridge o η v n i j)

set_option maxHeartbeats 1200000
include t c hl

theorem level_zero :
    atLevel 0 (table a o η v) = (R).comp (c.column η) := by
  have hb := Mark.Book.bridge t.ends t.dual t.dilation h c t.printed
  refine matrix_ext fun i j => ?_
  rw [atLevel_entry,table,adjust,pullback_apply,id_eq,ite_eq_left rfl,one_mul,
    ← atLevel_entry,hl,Frame.rung,one_mul,bridge,t.reads]
  change _ = R (c.column η (Pi.single j 1)) i
  rw [(t.emit c _).read R t.chain.G (t.gather c)]
  refine Eq.trans ?_ (Mark.Bridge.entry F t.L hb i j 0).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have he : count (F.bridge q.1 q.2 0).2 = 0 := by
    rw [Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
      Pattern.count_at]
  rw [Calibration.High.weight,he,pow_zero,one_mul]
  rfl

theorem level_marked (n : ℕ) :
    atLevel (n+1) (table a o η v) =
      (F.rung (n+1) / γ^(n+1)) • (R).comp ((a • h.advance n).comp (c.column η)) := by
  have hb := Mark.Book.bridge t.ends t.dual t.dilation h c t.printed
  refine matrix_ext fun i j => ?_
  rw [map_smul,smul_eq_mul,atLevel_entry,table,adjust,pullback_apply,id_eq,
    ite_eq_right (Nat.succ_ne_zero _),← atLevel_entry,hl,bridge,t.reads]
  change _ = _ * R ((a • h.advance n) (c.column η (Pi.single j 1))) i
  have hx := (t.emit c (Pi.single j 1)).advance h t.positive t.chain t.arms n
  rw [hx.read R t.chain.G (t.gather c),Mark.Chain.weighted_marked,map_smul,Pi.smul_apply,smul_eq_mul]
  have hm : t.chain.G (t.chain.marked n (t.chain.F (Pi.single j 1))) i =
      ∑ q : Fin F.ends.count × Fin F.ends.count,
        (F.ends.left i q.1 * F.ends.right j q.2) * t.V (F.bridge q.1 q.2 (n+1)) :=
    Mark.Bridge.entry F t.L hb i j (n+1)
  rw [hm,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Calibration.High.weight,F.count_bridge,mul_pow,pow_succ a]
  have hg := h.radius
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
