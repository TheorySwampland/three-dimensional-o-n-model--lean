module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Track

/-! Finite sums and the change from charged to uncharged atoms. -/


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

theorem Track.sum {β : Type} (I : Finset β) {a : β → (ι → ℝ) → Mass F u}
    {p : β → Mark.Space (Jet ℂ n)} (ha : ∀ i ∈ I, Track S (a i) (p i)) :
    Track S (fun z => ∑ i ∈ I, a i z) (∑ i ∈ I, p i) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      ha j (Finset.mem_insert_of_mem hj))

theorem Track.point (S : Sheet hn ψ h o x) (w : Slot.Local F u) :
    Track S (fun _ => Slot.point η w) (S.active w) := by
  have ha : 0 < S.rate := zero_lt_one.trans_le S.strong
  have hw := (Track.atom (S := S) w).const (S.rate ^ count w.val.2)
  simp only [High.atom,smul_smul,← mul_pow,mul_inv_cancel₀ ha.ne',one_pow,one_smul] at hw
  exact hw


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
