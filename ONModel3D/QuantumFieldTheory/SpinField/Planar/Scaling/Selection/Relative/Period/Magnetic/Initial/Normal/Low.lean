module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Fields
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Build
import Mathlib.Tactic.Linarith

/-! The ordinary stationary fields give the full calibration data at
the base point of any compatible spectral window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

namespace Fields

variable {a} {σ : ℝ} (u : Fields a (Δ+2*σ))

open Network.Flow (Realization Tuning Wide Steady)
open Network.Flow.Mark (Book)
open Network.Mobius.Table (Kit)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Flow.Slot (Room SpectralWindow)
open Letter.Period.Magnetic.Initial

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {E : (κ → ℝ) →L[ℝ] κ → ℝ} {c : Book κ}
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {t : ℝ} {η : Wide} {o : F.Tables} {l n j : ℕ}
    (h : Room F t η (F.ratio.val^(Δ+2*σ))) (p : Network.Flow.Slot.Placement F t)
    (w : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ)))
    (hr : Realization F N (normalizedKernel Q) Δ k f g E)
    (hd : (g.comp f).comp E = 1) (ho : Steady F.cost F.period_pos o (Network.Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    (he : F.ends = c.ends) (hi : Network.Flow.Mark.Orbit.Invariant c ℝ)
    (hl : 0 < l) (hb : F.ratio.val^l = (width m:ℝ)^n) (hj : 0 < j)

include u hr hd ho he hi hl hb hj w


theorem sheet {z : ℝ} {d : ℕ} (S₀ : Letter.Packet.Field.Radial.System Q Δ) (G : Layout F t z)
    (hD : 1 < d) (hodd : _root_.Odd d) (hval : F.ratio.val = d)
    (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ)
    (hQ : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    Nonempty (Letter.Period.Magnetic.Initial.Reading.Sheet η (Letter.Period.Magnetic.Report.source h p w j) G S₀ d) := by
  have hp := u.physical 0
  have hv := u.similarity 0 _ (u.ordinary 0)
  have ht := u.reference_printed 0 hr he
  rw [← ho η] at ht
  have hΔ := u.positive
  have ha : Admissible F η Δ :=
    ⟨Δ,σ,hη,by linarith,by linarith,by simpa only [sub_self,abs_zero] using hσ.le⟩
  obtain ⟨D⟩ := Letter.Period.Magnetic.Initial.Reading.actual w S₀ G hD hodd hval hσ hΔ.le ha hQ u.prepared.full
    hp ht he (hp.real_dual hr hd) hv hi (u.keeps 0 _)
    (u.replaces h p w hr hd ho he hi hl hb hj)
  exact ⟨D.sheet (Place.invariant h.fit hv ht)⟩

end Fields
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
