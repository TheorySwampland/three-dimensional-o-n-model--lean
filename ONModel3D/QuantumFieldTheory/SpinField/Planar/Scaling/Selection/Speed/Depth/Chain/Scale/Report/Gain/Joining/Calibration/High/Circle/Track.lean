module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Assembly

/-! Keep the analytic coefficient on each input atom. It is traced
only when passing to the state space over the finite jet algebra. -/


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

inductive Track (S : Sheet hn ψ h o x) : (U → E) → Mark.Space J → Prop
  | atom (w : Slot.Local F u) : Track S (fun _ => High.atom S.rate η w) (S.state w)
  | zero : Track S (fun _ => 0) 0
  | add {a b p q} (ha : Track S a p) (hb : Track S b q) :
      Track S (fun z => a z + b z) (p+q)
  | scale {a p} (ha : Track S a p) {c : (ι → ℝ) → ℝ} (hc : AnalyticAt ℝ c 0) :
      Track S (fun z => c z • a z) ((trace hn ψ).take c • p)

variable {a b : (ι → ℝ) → Mass F u} {p q : Mark.Space (Jet ℂ n)}

theorem Track.analytic (ha : Track S a p) : AnalyticAt ℝ a 0 := by
  induction ha with
  | atom w => exact analyticAt_const
  | zero => exact analyticAt_const
  | add _ _ ia ib => exact ia.add ib
  | scale _ hc ih => exact hc.smul ih

theorem Track.const (ha : Track S a p) (c : ℝ) :
    Track S (fun z => c • a z) (c • p) := by
  have hv := ha.scale (c := fun _ => c) analyticAt_const
  rw [Mark.Trace.fixed,IsScalarTower.algebraMap_smul J] at hv
  exact hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
