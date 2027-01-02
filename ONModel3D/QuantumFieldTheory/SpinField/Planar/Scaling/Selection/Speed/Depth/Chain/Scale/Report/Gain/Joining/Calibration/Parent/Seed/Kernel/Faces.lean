module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Observed

/-! Read both covariant endpoint polynomials before any change of price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel

open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Calibration.Parent.Seed.Orbit (Token)
open Spherical.Moment (Signed)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)


open Mark.Group.Band (Covariant)

theorem faces :
    Covariant sp e (Mark.column t.frame ℝ) ∧ Covariant sp e (rear t.frame) := by
  have h := Mark.Group.Band.covariant_front sp e ℝ (b := t.book) (c := c₀) rfl
  rw [show t.book.front ℝ Frame.unit = Mark.column t.frame ℝ from
    funext (Mark.Book.front_unit (J := ℝ) t.book_ends)] at h
  refine ⟨h,?_⟩
  rw [rear_eq t.book_ends]
  exact Mark.Group.Band.covariant_rear sp e ℝ (d := d₀) rfl

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem restore {F G : Frame κ} (he : F.ends = G.ends) {x : κ → ℝ}
    (h : Experiment.Price.Fixed F x) : Experiment.Price.Fixed G x := by
  have hc : Mark.column F ℝ = Mark.column G ℝ := by
    cases F
    cases G
    dsimp only at he
    subst_vars
    rfl
  intro g
  rw [← hc]
  exact h g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel
end
