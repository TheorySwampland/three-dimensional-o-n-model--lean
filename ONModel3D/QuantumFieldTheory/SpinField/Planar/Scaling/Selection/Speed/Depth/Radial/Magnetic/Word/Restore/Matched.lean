module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair

/-! Use the band Markov identity against the true mass of a single terminal record. Its inputs are all exterior to the marked cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Recovery.Layer.Band.Tree (extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open Letter.Packet.Field.Annulus (within beyond band)
open QFTInfra.Foundation (Point)
open Survey (Index shell blocks stop thickness extentBox)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le info_mono)
open Contact (Parcel)
open MeasureTheory

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {j k : ℕ} {w : List Signal.Mark}
    {μ : FieldLaw 2} {U : Reader (A × Tag.Bits)} {δ : ℝ}
    {J : Channel (width m) (A × Tag.Bits)}

local notation "L" => thickness 4 j
local notation "Y" => shell m g L
local notation "V" => surface μ U m g ∘ w.get
local notation "P" => Survey.outcome J Y w U.sensor μ
local notation "Z" => Survey.Record Y w (A × Tag.Bits)

open Meet.Mixing.Private (observe)
open Survey (Output marker singleDraw sites)
local notation "Aver" => observe U.sensor (sites J Y w)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem matched (hc : Meet.Mixing.Interior J) (ht : Meet.Restart.Tight U)
    (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ L) (h : Parcel m g k j J w)
    (hm : Product.Markov μ) (i : Index w) (z : Output Y w (A × Tag.Bits) i) :
    (∫ ω, Aver (singleDraw J Y w i z) ω * read U (w.get i) ω ∂μ.toMeasure) =
      ∫ ω, Aver (singleDraw J Y w i z) ω * (V) i ω ∂μ.toMeasure := by
  let a := w.get i
  have hd := (h.gaps.2.2.2 i).1
  let E := beyond (center a) (scale m g a)
  have hs := scale_lower hg hh hd
  have hx := read_measurable ht hs
  have hy : Measurable[info E] (Aver (singleDraw J Y w i z)) := by
    refine @Meet.Mixing.Private.local_read (A × Tag.Bits) (Field 2) _ (info E) _
      U.sensor.read 0 _ _ (Survey.focused_read J Y w i z) ?_
    intro x h' b
    exact (cell_mass ht _ b).mono
      (info_mono (cell_beyond hb hg hh hd hc (mem_filter.mp h').2)) le_rfl
  have hX : MemLp (read U a) 2 μ.toMeasure :=
    .of_bound (hx.mono (info_le _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (read_le U a ω))
  have he := Letter.Packet.Field.Annulus.pair
    (hm _ _ (lt_of_lt_of_le zero_lt_two hs)) hx hy hX
    (Meet.Mixing.Private.memLp U.sensor μ _ _)
  simp_rw [mul_comm (Aver _ _) _]
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
