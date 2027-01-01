module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template

/-! The two columns in the real template come from the same
averaged families as in the high spherical cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark
open Network.Eliminate (low Label averaged)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Mobius.Table (Outside)
open Mark.Group.Band (Covariant covariant_front covariant_rear)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}
    {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}

omit [FiniteDimensional ℝ (low Q Δ P)] in
theorem stable {x : κ → Space ℝ} (hx : Covariant s e x) : Stable x := by
  intro g i
  rw [spatial,hx]
  exact ⟨_,fill_apply _ _⟩

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Network.Flow.Grade.Template s e u y a b A β j c₀ d₀ v)

theorem coherent : Coherent p.book :=
  ⟨stable (covariant_front s e ℝ (b := p.book) (c := c₀) rfl),
    stable (covariant_rear s e ℝ (b := p.book) (d := d₀) rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
