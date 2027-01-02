module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Pair

/-! The unit normalization at one axis determines the true two-point law on each signed field. Use the original spherical data with this same kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Chain.Scale.Report.Gain
open Joining
open Joining.Packet.Signed.Restart (Bundle)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Survey (shell thickness)
open Contact (marks stationaryPoint)
open Meet.Mixing (mean)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

variable {A κ I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {F : Frame κ} {b : Book κ} {l : Filter I}
    {P : I → FieldLaw 2} {δ : I → ℝ} {H : I → Reference.Source}
    {q : I → Letters (A × Tag.Bits)} {k : I → Critical.Interaction.Kernel 2}
    {A₀ : Seminorm ℝ (SpinTest 2)} {Q : FieldLaw 2} {D : ℝ}
    {U : Reader (A × Tag.Bits)} {W : I → Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
    {z u h τ ε : ℝ}

omit [Nonempty A] in
theorem amplitude (hQ : Spherical.Base (normalizedLaw Q))
    (hG : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (hp : ∀ᶠ i in l, Spherical.Physical Q A₀ D (H i) (P i) (k i) (δ i))
    (hb : ∀ᶠ i in l, Bundle (P i) (δ i) K (q i) β U (W i) z u h τ)
    (ha : ∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1) :
    ∀ᶠ i in l, Spherical.Data (P i) (k i) (δ i) ∧
      Critical.Interaction.UnitTwoPoint (k i) (δ i) ∧ Spherical.Smooth (k i) := by
  filter_upwards [hG,hp,hb,ha] with i hg hp hb ha
  exact ⟨(Spherical.realized hp hQ hg).2,Spherical.Projection.Coupling.Tower.twoPoint hp hb.signed ha,
    hp.smooth⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
