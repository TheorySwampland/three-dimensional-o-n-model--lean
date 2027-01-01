module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Exterior

/-! Apply the very same top template to all traced outputs. -/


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

open Network.Flow.Joint.Change (exterior exterior_apply)

set_option maxHeartbeats 900000 in
theorem Track.gather (ha : Track S a p) :
    sampled (trace hn ψ) (fun z => exterior F h o (x z) (a z)) = S.chain.G p := by
  funext i
  let v (j : Fin F.ends.count) (z : U) :=
    pairing h.fit.one h.upper η (S.high j).word o (x z) (a z)
  have he (z : U) : exterior F h o (x z) (a z) i = ∑ j, F.ends.left i j * v j z := by
    rw [exterior_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [sampled,he]
  rw [Mark.Trace.weighted _ _ (f := v) (fun j => ha.paired (S.high j)),S.high_row]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (algebraMap ℝ J (F.ends.left i j) * ·) (ha.read (S.high j))).trans
    (Algebra.smul_def (F.ends.left i j) (S.reading (S.high j) p)).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
