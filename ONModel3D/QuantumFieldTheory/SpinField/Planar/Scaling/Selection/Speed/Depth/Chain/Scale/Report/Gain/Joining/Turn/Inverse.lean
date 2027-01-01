module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Trial

/-! Conjugate the entire Laurent response before extracting individual residual coefficients. The two radii may be different. -/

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
open Slot.Line (move move_mul)

open Calibration.High (kernel residual)
local notation "E" => Mass F u
variable {A : ListTable κ} {B : Mass F u →L[ℝ] κ → ℝ}

set_option maxHeartbeats 1000000 in
theorem transforms_residual (h : Room F u η γ) (a : ℝ)
    (hc : Coupling sp e η (c.column η) B)
    (ht : ∀ g n, Commute (rotate sp e g) (atLevel n A)) (n : ℕ) :
    Transforms η (residual h c a A B n) := by
  intro g x y hx
  have hi := inverse_commutes (commutes_denominator (ht g) h.radius.le h.small)
  let D := (Slot.denominator F γ A)⁻¹ʳ
  let U := a • h.positive
  let P := Line.move 0 (c.column η)
  let H := Line.move 0 B
  have hU : Aligned η g (U (Line.atom x)) (U (Line.atom y)) :=
    (Aligned.atom hx).positive h a
  have hH : H (U (Line.atom y)) = Line.move 0 (rotate sp e g) (H (U (Line.atom x))) := by
    apply BoundedContinuousFunction.ext
    intro j
    simp only [H,Line.move_apply,sub_zero]
    exact hc.read g (hU j)
  have hD : D (H (U (Line.atom y))) = Line.move 0 (rotate sp e g) (D (H (U (Line.atom x)))) := by
    rw [hH]
    exact congrArg (fun Z : Transfer κ => Z (H (U (Line.atom x)))) hi.eq.symm
  have hP : Aligned η g (P (D (H (U (Line.atom x))))) (P (D (H (U (Line.atom y))))) := by
    intro j
    simp only [P,hD,Line.move_apply,sub_zero]
    exact hc.front g _
  have hK : Aligned η g (kernel h c a A B (Line.atom x)) (kernel h c a A B (Line.atom y)) :=
    ((Aligned.atom hx).add hU).add (hP.positive h a)
  rw [Calibration.High.coefficient,Calibration.High.coefficient,map_smul]
  exact (hK _).smul _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem Transforms.equal {T : E →L[ℝ] E} (hT : Transforms η T)
    {x y : E} (hx : Same η x y) : Same η (T x) (T y) := by
  simpa only [Cube.push_one] using hT 1 x y (by rw [Cube.push_one]; exact hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
