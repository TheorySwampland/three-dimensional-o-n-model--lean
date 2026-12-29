module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side

/-! The exact planar annulus shields the exterior readout from the small cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Arm.Opening.Guard (corner)
open Equator.Arm.Opening.Guard.Corner (cube_le)
open Equator.Plane (layer)
open Equator.Prior (flat)
open Equator.Prior.Volume (mem_flat mem_layer flat_time)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

private theorem mem_centered {n : ℕ} {x : Site} : x ∈ move 0 (box n) ↔ x ∈ box n := by
  simpa using mem_move (Λ := box n) 0 x

theorem shield {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ M ≥ K*r, ∀ H ≥ M,
      Layer.cmi ν (flat (layer M \ layer r))
        (box (r+1) \ flat (layer M \ layer r)) (flat (layer H \ layer M)) ≤ ε := by
  obtain ⟨m,hm⟩ := corner hν ε hε
  let K := max 2 (2*m)
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hm, eventually_ge_atTop 1] with r hr hr₁
  intro M hM H _
  have hsize : m*(r+1) ≤ M := calc
    _ ≤ m*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*m)*r := by ac_rfl
    _ ≤ K*r := Nat.mul_le_mul_right _ (le_max_right _ _)
    _ ≤ M := hM
  refine hr 0 _ _ _ (fun _ hx => flat_time hx)
    (fun x hx => mem_centered.mpr (Finset.mem_sdiff.mp hx).1) ?_
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hx
  have hyM := mem_centered.mp (cube_le hsize hy)
  exact (Finset.mem_sdiff.mp hy').2
    (mem_flat.mp (mem_layer.mpr ⟨hyM,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
