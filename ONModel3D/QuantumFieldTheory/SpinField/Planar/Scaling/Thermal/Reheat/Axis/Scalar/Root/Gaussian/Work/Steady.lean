module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Quadrature.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Window.Drift

/-! The continuum response identity for every collection of steady magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

open FirstZero.Ball (RealWord)

theorem steady_work {K : Set (FieldLaw 2)} {H : ℝ}
    (ht : Current.BoundedTwist) (hd : d.Screened) (h : d.Settled S K H 0 1) (hH : 0 ≤ H)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Y ∈ K, ∀ t : ℝ, action t Y ∈ K)
    (hQ : Q ∈ K) (hF : Motion.Regular (d.limitTensor S Q))
    (l : Fin m → Fin 2) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}
    (hf : Steady f v P) :
    (∫ x, Motion.mixed (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) f x) =
      -∑ i, RealWord Q l (Motion.slot f v i) := by
  obtain ⟨r,D,hr⟩ := hf.room
  obtain ⟨q⟩ := sequence hS hg hη hc (hK hQ)
  let g (t : ℝ) (i : ℕ) :=
    q.drive i t l hf.compact v - q.work d i t l hf.compact P r D
  obtain ⟨u,hu⟩ := q.diagonal h hH hS hg hη hc hC hK hKi hQ hF l hr.radius D
    (g := g) (fun _ => q.balance ht hd hS hg hη hc hC l hf hr)
  have he := q.drift_limit hS l hf.compact v u.lattice u.positive u.small u.ratio
  have hw := u.work_limit hS hF hf hr
  have h₀ := hu.add hw
  rw [zero_add] at h₀
  exact tendsto_nhds_unique_of_eventuallyEq h₀ he (.of_forall fun k =>
    sub_add_cancel (q.drive (u.i k) (u.pitch k) l hf.compact v) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
