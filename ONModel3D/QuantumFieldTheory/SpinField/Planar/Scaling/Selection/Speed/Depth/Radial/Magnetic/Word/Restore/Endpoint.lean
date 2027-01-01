module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Remote

/-! A realized parcel allows a single stationary report to replace either power of its physical representative in the presence of all exterior data. -/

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

set_option maxHeartbeats 1000000 in
theorem endpoint (hc : Meet.Mixing.Interior J) (ht : Meet.Restart.Tight U)
    (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ L) (h : Parcel m g k j J w)
    (hw : L ≤ span m j → Wall hc μ U L (span m j) δ)
    (i : Index w) (d : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (W : Field 2 × Z → ℝ)
    (hW : Measurable[outside Y w i V (A × Tag.Bits)] W) (hW' : ∀ᵐ x ∂P, |W x| ≤ B) :
    |(∫ x, (P)[((V) i ∘ Prod.fst)^d | Survey.observedAt Y w Prod.snd i] x * W x ∂P) -
      ∫ x, (V) i x.1 ^ d * W x ∂P| ≤ (2*δ)*B := by
  have hf (l : Index w) : Measurable ((V) l) :=
    (surface_measurable ..).mono (info_le _) le_rfl
  have he (l : Index w) (hl : l ≠ i) (x) (hx : x ∈ Survey.legRegion J Y (w.get l)) (b) :
      Measurable[info (outer m g L (span m j) (w.get i))] fun ω => (U.sensor.read ω x).mass b :=
    (cell_mass ht x b).mono (info_mono (cell_outer hc hb hg hh h hl hx)) le_rfl
  have hF (l : Index w) (hl : l ≠ i) : Measurable[info (outer m g L (span m j) (w.get i))] ((V) l) :=
    (surface_measurable ..).mono (info_mono (band_outer hb hg hh h hl)) le_rfl
  have hx : Measurable[info (inner m g L (w.get i))] (((V) i)^d) :=
    ((surface_measurable ..).mono (info_mono (band_inner hb hg hh (h.gaps.2.2.2 i).1))
      le_rfl).pow_const _
  have hz : ∀ᵐ ω ∂μ.toMeasure, |(((V) i)^d) ω| ≤ 1 := by
    filter_upwards [surface_le μ U m g (w.get i)] with ω hω
    rw [Pi.pow_apply,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hω
  exact test Y w i U.sensor μ V hc (fun _ hl => leaves_disjoint hc hb hg h hl)
    hf he hF ⟨(hf i).pow_const _,hz⟩
    (fun Z' => hw (thickness_fits hg h i) (stop m g L (w.get i).2.1) (mother m g L (w.get i))
      _ Z' hx hz) B hB W hW hW'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
