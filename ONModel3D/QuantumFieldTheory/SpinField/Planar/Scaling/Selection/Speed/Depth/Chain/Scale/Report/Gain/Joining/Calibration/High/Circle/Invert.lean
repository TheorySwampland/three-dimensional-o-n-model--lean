module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Matrix

/-! At level zero the bridge carries no new marks. The extracted
matrix is therefore exactly the physical Gram operator. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n}
    {x : (ι → ℝ) → Table.Map X.F.Tone}
    (S : Sheet hn ψ X.h X.o x)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "J" => Jet ℂ n

theorem traced_gram (hx : x 0 = X.base) :
    (trace hn ψ).matrix (X.gram ∘ x) = S.chain.gram := by
  have hd := S.analytic.continuousAt.tendsto
  rw [hx] at hd
  have he := hd.eventually X.entries
  have hb := Mark.Book.bridge S.eq S.inverse S.dilates X.h X.c S.printed
  refine Mark.vector_ext fun j => funext fun i => ?_
  rw [Mark.Trace.matrix_single]
  refine ((trace hn ψ).congr (g := fun z => Slot.bridge X.o η (x z) 0 i j)
    (he.mono fun _ hz => hz i j)).trans ?_
  refine ((trace hn ψ).weighted_diagram X.o η S.analytic
    (fun q : Fin X.F.ends.count × Fin X.F.ends.count =>
      X.F.ends.left i q.1 * X.F.ends.right j q.2)
    (fun q => X.F.bridge q.1 q.2 0)).trans ?_
  refine Eq.trans ?_ (Mark.Bridge.entry X.F S.form hb i j 0).symm
  refine Finset.sum_congr rfl fun q _ => ?_
  have h₀ : count (X.F.bridge q.1 q.2 0).2 = 0 := by
    rw [Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
      Pattern.count_at]
  rw [h₀,pow_zero,one_smul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
