module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Endpoint

/-! Each leg observes its own terminal report and has access to all other bands and reports as exterior data. Both powers use one error. -/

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

set_option maxHeartbeats 800000 in
theorem measured (hc : Meet.Mixing.Interior J) (ht : Meet.Restart.Tight U)
    (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ L) (h : Parcel m g k j J w)
    (hδ : 0 ≤ δ) (hw : L ≤ span m j → Wall hc μ U L (span m j) δ) :
    Meet.Marker.Ring P (Survey.observedAt Y w Prod.snd)
      (fun i => outside Y w i V (A × Tag.Bits)) (fun i => (V) i ∘ Prod.fst) 1 (2*δ) := by
  have hf (i : Index w) : Measurable ((V) i) :=
    (surface_measurable ..).mono (info_le _) le_rfl
  exact ⟨le_rfl,mul_nonneg zero_le_two hδ,fun i => measured_key Y w i,
    fun i => (Survey.external_measurable Y w i V hf).comap_le,
    fun i _ hij => outside_key Y w i V hij,
    fun i _ hij => outside_leg Y w i V hij,
    fun i => (hf i).comp measurable_fst,
    fun i => (Survey.outcome_first J Y w U.sensor μ).quasiMeasurePreserving.ae
      (surface_le μ U m g _),
    fun i d _ => endpoint hc ht hb hg hh h hw i d⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
