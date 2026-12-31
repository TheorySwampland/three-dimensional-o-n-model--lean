module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Measured

/-! The mark exponent, auxiliary band and block periods are
chosen after the requested power. The final positive activity
estimate works on the resulting graph measure space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Critical NonGaussian MeasureTheory Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Equator.Rigid (Measured)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {Q : FieldLaw 2} {Δ A u : ℝ} {η : Wide} {β : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}

theorem measured (M : ℕ) (s : Spectrum Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hA : 4096 ≤ A) (hβ : 1 < width β)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    let p := (M:ℝ)+4
    let _ : FiniteDimensional ℝ (low Q Δ p) := s.system.finite p
    ∃ d > p, ∃ N : ℕ, ∀ᶠ j : ℕ in atTop, ∃ X : Supply (Fin N) Q Δ p d u η,
      X.F.period = width β ∧ X.F.long = j ∧ X.F.protect = A ∧
      ∀ K ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, Positive X M β n K := by
  let p := (M:ℝ)+4
  let _ : FiniteDimensional ℝ (low Q Δ p) := s.system.finite p
  obtain ⟨d,hd,N,he⟩ := Calibration.High.measured s hν hS hf hw hQ
    (by unfold p; positivity : 0 ≤ p) hA hβ hu hu' hη
  refine ⟨d,hd,N,?_⟩
  filter_upwards [he] with j hj
  obtain ⟨X,hX,hj,hF⟩ := hj
  exact ⟨X,hX,hj,hF,fun _ hK => positive X hd hX hK⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
