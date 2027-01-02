module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealStamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample

/-! Recover the inverse and every printed row directly from the central template at each width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Critical
open Network.Eliminate (low Label averaged realize)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Equator.Rigid (normalizedKernel)
open Spherical.Moment (Exchangeable)
open Calibration.Parent.Seed.Orbit (entry_bound)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : κ → Label a b →₀ ℝ}
    {v : κ → Mobius.Table.Outside →₀ ℝ} {price : ℝ}
    (t : Grade.Template sp e q y a b L β j c v price)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem permute (s : Spectrum Q Δ) : Exchangeable (normalizedKernel Q) := by
  intro n σ c x
  by_cases hx : Function.Injective x
  · exact Mobius.Table.symmetric s.system.geometry.conformal _ c x hx σ
  have he : ¬ Function.Injective (x ∘ σ) := by
    intro h
    apply hx
    have hi := h.comp σ.symm.injective
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at hi
    exact hi
  simp only [normalizedKernel,Equator.Magnetic.kernel,ite_eq_right hx,ite_eq_right he,mul_zero]

open ContinuousLinearMap (adjoint)

def matrix (_ : Grade.Template sp e q y a b L β j c v price) :=
  Coordinate.dual e (realize e (averaged sp.system sp.orthogonal e c) Q Δ)
    (adjoint (realize e (averaged sp.system sp.orthogonal e v) Q Δ))

theorem right (x : κ → ℝ) :
    Mark.gram t.frame (Grade.law (normalizedKernel Q) Δ) (matrix t x) = x :=
  (Grade.law_agrees _ _).real_dual t.result.valid t.result.control.dual' x

theorem printed (η : Wide) :
    t.book.Printed (Grade.law (normalizedKernel Q) Δ) (matrix t).toLinearMap t.frame
      (t.gain.actual η (t.frame.slice t.gain.sheet η.width)) := by
  rw [Grade.Gain.actual,t.gain.down_slice,t.frame.put_slice,t.result.solution.steady η]
  exact Mark.Book.printed_reference t.result.valid.fit t.book_ends t.result.valid.prints
    t.result.valid.linear.dual (Grade.law_agrees _ _) (Grade.law_similar sp.system.geometry.conformal)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
