module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Intrinsic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law

/-! At each physical zero the legal period readings fix the lifted functional, including all untuned leg lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Joint.Detect (tiny)
open Mark (word moment)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)

def Reads (z : (Fin r → ℝ)) (K : Kernel 2) (δ : ℝ) : Prop :=
  y.exponent z = δ ∧ ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
    Mark.datum o η y.x w z = moment (law K δ) w

variable {y} {z : (Fin r → ℝ)} {K : Kernel 2} {δ : ℝ}

theorem Reads.pull (h : y.Reads z K δ) (hc : (magneticExtension K).IsConformal (fun _ => δ))
    (w : Family) : y.pull w z = moment (law K δ) w := by
  by_cases hw : Function.Injective (locations w)
  · let d := fine (F := F) w hw
    obtain ⟨hl,ht⟩ := fine_ok (F := F) w hw
    rw [Survey.pull,dite_eq_left hw]
    change y.adjust w d z * Mark.datum o η y.x (tiny w d) z = _
    have hv : Function.Injective (locations (tiny w d)) := hw
    rw [h.2 _ hl ht (fun _ => rfl),law_entry hc,law_entry hc,ite_eq_left hv,
      ite_eq_left hw,← mul_assoc]
    refine congrArg (· * _) ?_
    rw [adjust,h.1,units,units]
    change _ * (∏ _ : Fin w.1, d.val ^ δ) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ((w.2 i).first / d.val)^δ * d.val^δ = _
    rw [← Real.mul_rpow (div_pos (w.2 i).first_pos d.property).le d.property.le,
      div_mul_cancel₀ _ d.property.ne']
  rw [Survey.pull,dite_eq_right hw,law_entry hc,ite_eq_right hw]

theorem Reads.law_eq (h : y.Reads z K δ)
    (hc : (magneticExtension K).IsConformal (fun _ => δ)) :
    y.lifted z = law K δ := by
  refine LinearMap.ext fun v => ?_
  induction v using AddMonoidAlgebra.induction_on with
  | of m =>
    have he := h.pull hc (Mark.Source.list id m)
    rw [moment,Mark.Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,
      Multiset.map_id] at he
    change y.lifted z (AddMonoidAlgebra.single m 1) = law K δ (AddMonoidAlgebra.single m 1)
    rw [lifted,Speed.Depth.Radial.Magnetic.Word.Cut.Free.functional_single,one_mul]
    exact he
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,map_smul,hx]

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
