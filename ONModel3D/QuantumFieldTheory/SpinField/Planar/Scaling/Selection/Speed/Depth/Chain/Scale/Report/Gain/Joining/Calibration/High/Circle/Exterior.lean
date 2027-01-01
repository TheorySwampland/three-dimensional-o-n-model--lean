module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Particle

/-! The same state determines all exterior pairings. -/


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

theorem Track.paired (ha : Track S a p) (O : S.Outside) :
    AnalyticAt ℝ (fun z => pairing h.fit.one h.upper η O.word o (x z) (a z)) 0 :=
  analytic_apply ((pairing_analytic h.fit.one h.upper η O.word o _).comp S.analytic)
    ha.analytic

set_option maxHeartbeats 1100000 in
theorem Track.read (ha : Track S a p) (O : S.Outside) :
    (trace hn ψ).take (fun z => pairing h.fit.one h.upper η O.word o (x z) (a z)) =
      S.reading O p := by
  induction ha with
  | atom w => exact charged_read S O w
  | zero =>
    simp only [map_zero]
    rw [Mark.Trace.fixed,map_zero]
  | add ha hb ia ib =>
    simp only [map_add]
    rw [take_add _ (ha.paired O) (hb.paired O),ia,ib]
  | scale ha hc ih =>
    simp only [map_smul,smul_eq_mul]
    rw [Mark.Trace.mul _ hc (ha.paired O),ih]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
