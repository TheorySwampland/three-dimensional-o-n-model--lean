module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Observed

/-! Keep the inverse Gram map and the physical law of the actual survey point together with its renewal identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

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
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open High.Interpret (Stamp)
open Symmetry.Cube (PhysicalLaw)

variable {σ : ℝ} {k : ℕ} {X₀ : Supply κ Q Δ p d u μ}
    {h : Supply.Gap σ Q Δ d} {b : Table.Map X₀.F.Tone} {x : Table.Map t.frame.Tone}
    {ν : FieldLaw 2} {K : Kernel 2} {δ : ℝ}

structure Reading (X₀ : Supply κ Q Δ p d u μ) (h : Supply.Gap σ Q Δ d) (k : ℕ)
    (b : Table.Map X₀.F.Tone) (η : Wide) (x : Table.Map t.frame.Tone)
    (ν : FieldLaw 2) (K : Kernel 2) (δ : ℝ) where
  stamp : Stamp X₀.h X₀.m.a X₀.o b
  data : Spherical.Data ν K δ
  orthogonal : OrthogonalLaw ν
  book : stamp.b = t.book
  kernel : stamp.L = Grade.law K δ
  dual : ∀ z, Mark.gram t.frame (Grade.law K δ) (stamp.D z) = z
  printed : t.book.Printed (Grade.law K δ) stamp.D t.frame (t.gain.actual η x)
  observed : X₀.Observed h k b stamp

variable {t}

theorem Reading.sampled (e₀ : Reading t X₀ h k b η x ν K δ) : Turn.Sampled t η x :=
  ⟨ν,K,δ,e₀.stamp.D,e₀.data,e₀.orthogonal,e₀.dual,e₀.printed⟩

theorem Reading.physical (e₀ : Reading t X₀ h k b η x ν K δ) :
    PhysicalLaw X₀ b e₀.stamp := by
  refine ⟨?_,?_,ν,K,δ,e₀.kernel,e₀.data,e₀.orthogonal⟩
  · rw [e₀.book]
    exact Symmetry.Cube.coherent t
  rw [e₀.book]
  exact t.invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
