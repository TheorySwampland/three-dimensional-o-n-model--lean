module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram

/-! The interior and exterior maps transform on the same coordinate space, including at a nonzero physical mark. -/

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

structure Coupling (η : Wide) (P : V →L[ℝ] Mass F u) (B : Mass F u →L[ℝ] V) : Prop where
  front : ∀ (g : Group3) z,
    Same η (Cube.push g (P z)) (P (rotate sp e g z))
  back : ∀ (g : Group3) x, B (Cube.push g x) = rotate sp e g (B x)
  equal : ∀ x y, Same η x y → B x = B y

include t he hf hr in
theorem coupling (hi : Invariant F Φ) (hp : Cube.Preserves F Φ) :
    Coupling sp e η (c.column η) R := by
  have st : Stamp h a O (F.slice O η.width) :=
    { t with reads := by rw [F.put_slice]; exact t.reads }
  rw [← exterior_put]
  refine ⟨column sp e c hf,?_,?_⟩
  · intro g x
    exact read_chart _ _ _ _ g (Experiment.Price.covector st c b he sp e hr hp g x)
  intro x y hx
  exact Experiment.Price.same_row c (hx.observed h hi)

namespace Coupling

variable {sp e} {B : Mass F u →L[ℝ] κ → ℝ} {P : (κ → ℝ) →L[ℝ] Mass F u}
    (hB : Coupling sp e η P B)
include hB

theorem read (g : Group3) {x y} (hx : Same η (Cube.push g x) y) :
    B y = rotate sp e g (B x) :=
  (hB.equal _ _ hx).symm.trans (hB.back g x)

theorem gram (g : Group3) (z : V) :
    B (P (rotate sp e g z)) = rotate sp e g (B (P z)) :=
  hB.read g (hB.front g z)

theorem marked (h : Room F u η γ) (a : ℝ) (n : ℕ) (g : Group3) (z : V) :
    B ((a • h.advance n) (P (rotate sp e g z))) =
      rotate sp e g (B ((a • h.advance n) (P z))) := by
  apply hB.read
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,Cube.push_advance]
  exact ((hB.front g z).advance h n).smul a

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
