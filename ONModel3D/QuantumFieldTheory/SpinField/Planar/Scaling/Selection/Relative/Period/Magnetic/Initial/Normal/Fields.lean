module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual

/-! Specialize the real replacement identity to the stationary fields.
The leading rate and the normalization use the same rational relation
between the long dilation and the parent width. -/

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
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Flow.Slot (Room SpectralWindow)
open Initial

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

theorem replaces : Normal.Replaces h p o j := by
  obtain ⟨ht,hn⟩ := u.real_weights 0 w.gauge hl hb
  have hs := u.ordinary 0
  refine Normal.actual h p w hr hd ho he (u.physical 0) (u.similarity 0 _ hs)
    hi (u.keeps 0 _) (u.parity 0 _) (u.dilation 0 _ hs _) ht hj (hn j) ?_
  rw [w.gauge.height]
  exact u.real_center 0 _

end Fields
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
