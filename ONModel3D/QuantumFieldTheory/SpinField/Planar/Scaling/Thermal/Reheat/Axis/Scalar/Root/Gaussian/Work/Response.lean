module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Steady
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Result

/-! Construct the continuum thermal plates with the full solenoidal response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical QFTInfra.Foundation
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady)
open Infrared (cluster)

variable {S : LatticeFamily} {K : Set (FieldLaw 2)} {P Q : FieldLaw 2}
    {G : ℝ → ℝ} {η c C : ℝ} {d : Design} {H : ℝ}

/-- The linear work of an arbitrary compact divergence-free velocity is
the derivative of every separated magnetic word that it transports. -/
theorem response (ht : Current.BoundedTwist) (hd : d.Screened)
    (h : d.Settled S K H 0 1) (hH : 0 ≤ H)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Y ∈ K, ∀ t : ℝ, action t Y ∈ K)
    (hQ : Q ∈ K) (hF : Motion.Regular (d.limitTensor S Q)) :
    Motion.Response Q (d.limitTensor S Q) := by
  intro n l v hv u f hs hf hu
  obtain ⟨B,hB,rfl⟩ := Work.Stream.exists_potential hv
  have he : Steady f u B := by
    refine ⟨hf,hs,hB,fun k x hx => ?_⟩
    exact (Filter.eventually_all.mpr fun i => hu k i x hx).mono fun _ h => funext h
  exact Work.steady_work ht hd h hH hS hg hη hc hC hK hKi hQ hF l he

/-- The physical construction can retain the very same screened net
that yields the continuum plate readings. -/
theorem plates (ht : Current.BoundedTwist) (hS : IsRawField S) (hg : Growth η c C)
    (hc : 0 < c) (hC : 0 < C) (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (B : ∀ Q ∈ cluster P G, Reflection Q) :
    ∃ (d : Design) (H D : ℝ) (m : Plate.Measurements (cluster P G) D),
      0 ≤ H ∧ d.Settled S (cluster P G) H 0 1 ∧ d.Screened ∧ m.chart = B ∧
      m.tensor = (fun Q _ => d.limitTensor S Q) ∧
      ∀ Q hQ, Plate.Euclidean Q (m.tensor Q hQ) := by
  have hη := ho.strict.gap
  have hi : ∀ Q ∈ cluster P G, ∀ t : ℝ, action t Q ∈ cluster P G := fun _ hQ => ho.invariant hQ
  obtain ⟨d,H,hH,h,hd,D,f,hf,hcom,hvis,hturn,hreg,hx⟩ :=
    smooth_design ht hS hg hη hc hC hsub hi
  have hw : ∀ Q hQ, Motion.Response Q (f.tensor Q hQ) := by
    rw [hf] at hreg ⊢
    exact fun Q hQ => response ht hd h hH hS hg hη hc hC hsub hi hQ (hreg Q hQ)
  exact ⟨d,H,D,f.measurements hS hg hc ho hsub hcom hvis B hx,hH,h,hd,rfl,hf,
    f.euclidean hS hg hc hC ho hsub hcom hturn hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
