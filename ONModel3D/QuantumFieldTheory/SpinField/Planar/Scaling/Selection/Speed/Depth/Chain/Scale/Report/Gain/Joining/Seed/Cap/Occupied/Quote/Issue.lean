module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Quote

/-! Give the price and width for the original template before taking the transported high observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.Parent.Seed.Orbit (Display Bid)
open Critical MeasureTheory NonGaussian
open Spherical.Projection.Registration (Model)
open scoped Classical

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

abbrev Demand (sp : Spectrum Q Δ) :=
  ∀ {n l r : ℕ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis (Fin n) ℝ (low Q Δ P)}
    {q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : Fin n → Label a b →₀ ℝ}
    {v : Fin n → Mobius.Table.Outside →₀ ℝ} {price : ℝ},
    Grade.Template sp e q y a b L β j c v price → ℝ → ℝ → ℝ → ℝ


def issue (sp : Spectrum Q Δ) (p : Demand sp) : Calibration.Parent.Seed.Orbit.Quote sp :=
  fun t d u A => ⟨cost t.gain t.book Q Δ (p t d u A),chosen t.frame t.book,level_pos ..⟩

def basic (sp : Spectrum Q Δ) : Demand sp := fun _ _ _ _ => 1

theorem received (B : Display hν S p₀ sp y M w L U C₀) (p : Demand sp)
    (hc : C₀ = (B.bid (issue sp p)).cost)
    (A : ℝ) (ha : B.t.frame.protect ≤ A) (hA : Fit {B.t.frame with protect := A}) :
    ∃ m : Model B.t.frame, m.cost ≤ B.X.F.cost ∧
      Ready B.t.gain B.t.book Q Δ (p B.t B.d B.u U) A (B.bid (issue sp p)).width m := by
  have hl : 6 ≤ B.t.frame.long := by rw [B.t.long]; exact B.long
  obtain ⟨m,hm,h⟩ := install B.t.gain B.t.book Q Δ (p B.t B.d B.u U) A
    B.t.result.valid.fit ha hA hl
  exact ⟨m,hm.trans_le (B.quoted (issue sp p) hc),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
