module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# The distant endpoint of a chain of annuli

Inside the lattice cut graph one more free cube surrounds the second
insertion. Its wall moment costs one twist constant, independent of
the number of intermediate annuli.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Layer

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Construction.Visible Construction.WallGate
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Construction.Displacement.Report (wall)

variable {x : Site} {r s N k : ℕ} {X Y : Observable} {C D : ℝ}

theorem wall_support (hr : 0 < r) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box r : Set Site)) (x : Site) :
    DependsOn (fun σ => wall r Y (shift x σ)) (move x (box r) : Set Site) :=
  fun _ _ he => wall_dependsOn hr hY.1 hy fun _ hu =>
    he _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)

theorem endpoint (hr : 0 < r) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box r : Set Site)) {Ω : Finset Site}
    (hΩ : move x (box (4 * r)) ⊆ Ω) (hC : 0 < C)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C) :
    (∫ σ, |wall r Y (shift x σ)| ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) ≤
      C * prediction Y r := by
  have hW : IsBoundedObservable (wall r Y) := hY.gibbsAverage _
  have hV : IsBoundedObservable (fun σ => wall r Y (shift x σ)) := hW.translate x
  have hF : WallGate.Family Ω (fun _ : Unit => move x (box (4 * r)))
      (fun _ => move x (box r)) (fun _ => move x (cubeWall (4 * r))) :=
    ⟨fun _ => hΩ, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩
  have hx : x ∈ Ω := hΩ (by simpa using (mem_move x _).mpr (origin_mem (4*r)))
  have hb := hF.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨x, hx⟩
    (C := fun _ => C) (F := fun _ σ => wall r Y (shift x σ))
    (fun _ => hC) (fun _ => hc.move_by x) (fun _ => hV)
    (fun _ => wall_support hr hY hy x)
  rw [prediction_wall hY.1]
  simp only [Fintype.prod_unique] at hb
  exact hb.trans_eq (congrArg (C * ·) (shifted_integral hW.1.abs x (box (4*r))))

theorem far (hx : (s : ℝ) + r < ‖x‖) :
    Disjoint (box s) (move x (box r)) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have h : z - x ∈ box r := (mem_move x _).mp (by simpa using hz')
  have ht := norm_sub_le z (z - x)
  rw [sub_sub_cancel] at ht
  linarith only [ht, hx, mem_box_norm.mp hz, mem_box_norm.mp h]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
