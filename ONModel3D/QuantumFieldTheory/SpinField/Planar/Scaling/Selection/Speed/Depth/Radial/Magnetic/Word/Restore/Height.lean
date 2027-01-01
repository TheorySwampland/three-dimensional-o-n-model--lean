module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp

/-! A single linear threshold in the graph size can impose both the geometric parcel and a fixed eventual requirement on all observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded Fixed)
open Joining.Passage (Annular)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Letter.Packet.Field (Realizes)
open Carrier.Tier (Route)
open Meet.Mixing (mean)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}
    {r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {e D v b₀ a : ℝ} {p : Letters (A × Tag.Bits)}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem height {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j)
    (hC : 1 ≤ C) (hm : F.period = (width m:ℝ)) (hK : Meet.Mixing.Interior K)
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) :
    ∃ D ≥ C, ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t), P j ∧
      ∀ w, Geometry.Ready ε t j w → Contact.Parcel m g 0 j K (marks b t j w) := by
  obtain ⟨D,hD,hp⟩ := Contact.parcels F hm hK hτ he hg hε 0
  obtain ⟨M,hM,hl⟩ := Contact.enlarge (F := F) hP hC
  refine ⟨max M D,hM.trans (le_max_left ..),fun t j hj => ?_⟩
  have hx := F.size_nonneg t
  exact ⟨hl t j ((Layer.later hx (le_max_left ..)).trans hj),
    hp t j ((Layer.later hx (le_max_right ..)).trans hj)⟩

theorem fixed (hK : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hK 0)
    (hh : Homogeneous p) (hp : K.push p = p) (hs : Shielded r p e D) :
    ∃ z : ℝ, Fixed m r z e D p := by
  obtain ⟨z,hz,hz'⟩ := K.positive
  have hl := K.lower p hz.le hz'
  rw [hp] at hl
  exact ⟨z,Fixed.of_push hK hr hp hh hl hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
