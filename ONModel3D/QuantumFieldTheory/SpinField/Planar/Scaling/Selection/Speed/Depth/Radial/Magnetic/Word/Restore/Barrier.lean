module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Covered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Screen

/-! A fixed channel floor and canonical finite experiment give the same two barrier rates on all of the restored signed columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded)
open Joining.Passage (Annular Parameters)
open Joining.Passage.Cover (Canonical)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Joining.Packet.Signed.Restart (Bundle)
open Joining.History (Stage)
open Carrier.Tier (Route)
open Carrier.Balance (Book Track)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A Y : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : ℕ} {K : Channel (width m) A} {r : Route A (Word A m)} {J : Word A m → Law Y}
    {b : Y → A} {G : Book (Word A m) Y} {s : List (Stage (Word A m × Y))}
    {t : Track A r J b G} {o : Parameters} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U W : Reader A} {q : Letters A}
    {μ : FieldLaw 2} {Δ a u κ τ : ℝ}

open Joining.Passage (screened)
open Joining.Passage.Cover (price_pos)

variable {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d : I → ℝ}
    {p : I → Letters A} {V : I → Reader A}

theorem barrier (hm : 1 ≤ m) (hK : Meet.Mixing.Interior K)
    (hr : r.kernel = Meet.Terminal.rule hK 0) (hca : Canonical A r J s)
    (h : ∀ᶠ i in l, o.Realizes ν β K t s (p i))
    (hb : ∀ᶠ i in l, Bundle (P i) (d i) K (p i) β U (V i) a u κ τ) :
    ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∃ B > (0:ℝ),
      ∀ᶠ i in l, Shielded r (p i) c D ∧ Annular (p i) (o.d/2) B := by
  obtain ⟨z,hz,hf⟩ := K.positive
  obtain ⟨c,hc,D,hD,B,hB,hs⟩ :=
    screened hK hr o.rate (price_pos o.depth o.d o.E) hz
  refine ⟨c,hc,D,hD,B,hB,?_⟩
  filter_upwards [h,hb] with i hi hb'
  have hl := K.lower (p i) hz.le hf
  rw [hb'.base.fixed] at hl
  have hv := hs (p i) hb'.base.homogeneous hl hb'.base.fixed (hi.covered hm hca)
  exact ⟨hv.1,hv.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
