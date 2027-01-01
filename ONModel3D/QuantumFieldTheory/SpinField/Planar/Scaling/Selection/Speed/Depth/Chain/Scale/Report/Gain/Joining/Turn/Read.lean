module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Covector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

/-! For a moving sheet take the actual current table as base before pairing. Scalar covectors transform into the ordinary orthonormal coordinate action. -/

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

theorem read_chart (x y : V) (g : Group3)
    (hx : ∀ i, x i = ∑ l, ⟪e l,ρ g (e i)⟫ * y l) :
    y = rotate sp e g x := by
  let z := (chart e).symm y
  let w := (chart e).symm x
  have hu : ρ g⁻¹ z = w := by
    apply (chart e).injective
    funext i
    have he : ⟪ρ g (e i),ρ g (ρ g⁻¹ z)⟫ = ⟪e i,ρ g⁻¹ z⟫ :=
      (action sp.system sp.orthogonal g).inner_map_map (e i).val (ρ g⁻¹ z).val
    have hw : ρ g (ρ g⁻¹ z) = z := by
      rw [← bandTurn_mul,mul_inv_cancel]
      exact Subtype.ext (by rw [Eliminate.bandTurn_apply,map_one]; rfl)
    rw [hw] at he
    have hv (i : κ) : ⟪e i,z⟫ = y i := by
      rw [← Coordinate.component]
      exact congrFun ((chart e).apply_symm_apply _) i
    rw [Coordinate.component,← he,← e.sum_inner_mul_inner,
      show chart e w = x from (chart e).apply_symm_apply _,hx]
    exact Finset.sum_congr rfl fun j _ => by rw [hv,real_inner_comm]
  have hz : ρ g w = z := by
    rw [← hu,← bandTurn_mul,mul_inv_cancel]
    exact Subtype.ext (by rw [Eliminate.bandTurn_apply,map_one]; rfl)
  rw [rotate_apply,hz]
  exact ((chart e).apply_symm_apply _).symm

omit [Fintype κ] in
theorem exterior_put :
    exterior F h O (F.slice O η.width) = R := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  rw [exterior_apply,exterior_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  let A := Slot.pairing h.fit.one h.upper η (F.topWord j Frame.unit.2) O (F.slice O η.width)
  let B := Slot.pairing h.fit.one h.upper η (F.topWord j Frame.unit.2) o v
  have ha : Tested A := ⟨_,fun _ => rfl⟩
  have hb : Tested B := ⟨_,fun _ => rfl⟩
  refine congrFun (ha.ext_point η hb fun z => ?_) x
  unfold A B
  rw [Slot.pairing_point,Slot.pairing_point,F.put_slice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
