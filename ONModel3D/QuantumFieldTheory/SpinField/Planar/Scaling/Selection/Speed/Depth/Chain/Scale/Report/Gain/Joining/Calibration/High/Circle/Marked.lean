module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Arm

/-! A priced step inserts its exact number of marks. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {x : (ι → ℝ) → Table.Map F.Tone} {h : Room F u η γ}
    {S : Sheet hn ψ h o x}

local notation "E" => Mass F u
local notation "U" => (ι → ℝ)
local notation "J" => Jet ℂ n

variable {a b : (ι → ℝ) → Mass F u} {p q : Mark.Space (Jet ℂ n)}

theorem marked_state (S : Sheet hn ψ h o x) (j : ℕ) (w : Slot.Local F u) :
    S.state (armLabel h.fit h.upper h.lower j w) = S.chain.marked j (S.state w) :=
  Mark.Book.arm S.eq S.inverse S.dilates h.fit h.upper w.property j

set_option maxHeartbeats 1100000 in
theorem Track.marked (ha : Track S a p) (j : ℕ) :
    Track S (fun z => (S.rate • h.advance j) (a z))
      ((S.chain.weighted (algebraMap ℝ J (S.rate*γ))).marked j p) := by
  induction ha with
  | atom w =>
    simp only [High.advance_atom h (zero_lt_one.trans_le S.strong)]
    rw [Mark.Chain.weighted_marked,← marked_state,← map_pow,IsScalarTower.algebraMap_smul J]
    exact (Track.atom _).const _
  | zero => simp only [map_zero]; exact .zero
  | add _ _ ia ib => simp only [map_add]; exact ia.add ib
  | scale _ hc ih => simp only [map_smul]; exact ih.scale hc


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
