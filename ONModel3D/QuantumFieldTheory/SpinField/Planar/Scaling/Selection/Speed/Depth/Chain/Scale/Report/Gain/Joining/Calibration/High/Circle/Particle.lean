module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Sum

/-! The marked state of a single charged atom is tested after
multiplying back only the price of the exterior word. -/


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

set_option maxHeartbeats 900000 in
theorem charged_read (S : Sheet hn ψ h o x) (O : S.Outside) (w : Slot.Local F u) :
    (trace hn ψ).take (fun z => pairing h.fit.one h.upper η O.word o (x z)
      (High.atom S.rate η w)) = S.reading O (S.state w) := by
  have h₁ := S.book.state_eq S.form S.dual S.printed (O.remote.join h.fit h.upper w.property)
    (Slot.tuned_join F O.remote.tuned w.property.2.1)
  rw [S.book.socket_read S.form S.dual h.fit h.upper O.remote w.property O.socket,
    count_join] at h₁
  have h₂ := S.unweight (l := count O.word.2) (m := 0) (k := count w.val.2)
    (a := (trace hn ψ).diagram o η x (Flow.join O.word w.val))
    (b := O.form (S.state w)) S.strong h₁
  rw [pow_zero,one_smul] at h₂
  simp only [High.atom,map_smul,smul_eq_mul,pairing_point]
  change (trace hn ψ).take (fun z => (S.rate⁻¹)^count w.val.2 *
    Mark.datum o η x (Flow.join O.word w.val) z) = _
  rw [(trace hn ψ).const_mul _ (Mark.datum_analytic o η S.analytic _)]
  exact (Algebra.smul_def (S.rate⁻¹ ^ count w.val.2)
    ((trace hn ψ).diagram o η x (Flow.join O.word w.val))).symm.trans
      (h₂.trans (Algebra.smul_def (S.rate ^ count O.word.2) (O.form (S.state w))))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
