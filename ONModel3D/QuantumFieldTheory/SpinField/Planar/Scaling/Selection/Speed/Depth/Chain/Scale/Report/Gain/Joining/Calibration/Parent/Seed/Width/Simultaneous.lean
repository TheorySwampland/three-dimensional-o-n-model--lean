module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw.Physical

/-! Transport the observed covariance at both widths using one real stamp and the same fixed book. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Finset Filter Network Network.Flow
open Network.Eliminate (low Label)
open High.Interpret (Stamp)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

local notation "Y" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Spectrum Q Δ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {n₀ β₀ ℓ : ℕ} {r₀ r₁ L price : ℝ}
    {y : OrthonormalBasis (Fin n₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label r₀ r₁ →₀ ℝ} {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (book : Grade.Template sp e q y r₀ r₁ L β₀ ℓ c₀ d₀ price)
    (hbook : X.F.ends = book.book.ends)

set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

include hw book hbook in
theorem simultaneous :
    ∀ᶠ x in 𝓝 X.base, ∀ T : Stamp X.h X.m.a X.o x, Mark.Similar T.L → Preserved X x →
      Turn.Acts sp e X x ∧ Turn.Acts sp e (Y) (w x) := by
  have ht : Tendsto w (𝓝 X.base) (𝓝 (Y).base) := by
    rw [← show w X.base = (Y).base from X.F.slice_widen X.stable η θ hw]
    exact (w).continuous.tendsto _
  have hr := Mark.Group.Band.covariant_rear sp e ℝ (b := book.book) (d := d₀) rfl
  have hA := Turn.Raw.physical sp e X book.book hbook
    (Experiment.Price.front sp e X book hbook) hr
  have hB := Turn.Raw.physical sp e (Y) book.book hbook
    (Experiment.Price.front sp e (Y) book hbook) hr
  filter_upwards [hA,ht.eventually hB] with x ha hb T hs hp
  exact ⟨ha T hs hp,hb (widened X hw hθ T) hs (preserve X hw hθ hp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
