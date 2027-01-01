module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Level
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Group.Commute.Units

/-! Each of the matrices is equivariant separately. Moving the same finite-dimensional action over the bilateral line thus commutes with the entire denominator. -/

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

open Slot (Line ListTable Transfer denominator term term_summable)
open Slot.Line (move_mul)

theorem inverse_commutes {M : Type} [MonoidWithZero M] {x y : M} (hxy : Commute x y) :
    Commute x (y⁻¹ʳ) := by
  by_cases hy : IsUnit y
  · obtain ⟨v,rfl⟩ := hy
    rw [Ring.inverse_unit]
    exact hxy.units_inv_right
  rw [Ring.inverse_non_unit _ hy]
  exact Commute.zero_right _

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem commutes_move {T U : Block κ} (hT : Commute T U) (j : ℤ) :
    Commute (Line.move 0 T) (Line.move j U) := by
  rw [Commute,SemiconjBy,move_mul,move_mul,add_zero,zero_add,hT.eq]

theorem commutes_denominator {T : Block κ} {v : ListTable κ}
    (hT : ∀ n, Commute T (atLevel n v)) (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) :
    Commute (Line.move 0 T) (Slot.denominator F γ v) := by
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) v).hasSum (term_summable F hγ hl).hasSum
  have hh : (∑' n, term F γ n) v = ∑' n, term F γ n v := hs.tsum_eq.symm
  rw [Slot.denominator,_root_.sub_apply,ContinuousLinearMap.comp_apply,hh]
  refine (commutes_move (hT 0) _).sub_right (Commute.tsum_right _ fun n => ?_)
  change Commute _ (term F γ n v)
  rw [term,_root_.smul_apply,ContinuousLinearMap.comp_apply]
  exact (commutes_move (hT _) _).smul_right _

include t hl in
theorem commutes_level (hc : Coupling sp e η (c.column η) R) (g : Group3) (n : ℕ) :
    Commute (rotate sp e g) (atLevel n (table a o η v)) := by
  cases n with
  | zero =>
    rw [level_zero c t hl]
    exact ContinuousLinearMap.ext fun z => (hc.gram g z).symm
  | succ n =>
    rw [level_marked c t hl]
    apply Commute.smul_right
    exact ContinuousLinearMap.ext fun z => (hc.marked h a n g z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
