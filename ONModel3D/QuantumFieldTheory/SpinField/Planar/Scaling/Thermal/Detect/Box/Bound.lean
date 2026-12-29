module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox

/-! A pinning cost bounds products of separated wall predictions in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {x : Fin n → Site}

theorem shifted_integral {F : Observable} (hf : Measurable F) (a : Site) (D : Finset Site) :
    (∫ σ, F (shift a σ) ∂(volumeLaw β (move a D) 0 (exterior 0)).toMeasure) =
      ∫ σ, F σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure := by
  have he := XY.translate_free_volume (N := 2) β a D (exterior 0)
  rw [show shift a (exterior (N := 2) 0) = exterior 0 from rfl] at he
  rw [← he, StatisticalMechanics.translate, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift a).measurable.aemeasurable hf.aestronglyMeasurable]

theorem wall_bound (hν : Row β ν)
    {C : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hc : Cost β (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hx : Apart x r) : WallBound β ν x r (C ^ n) := by
  intro F hf hd
  let D := fun i => move (x i) (box (4 * r))
  let S := fun i => move (x i) (box r)
  let Y := fun i σ => F i (shift (x i) σ)
  have hy (i) : IsBoundedObservable (Y i) := by
    obtain ⟨h, M, hM⟩ := hf i
    exact ⟨h.comp (continuous_shift _).measurable, M, fun σ => hM _⟩
  have hl (i) : DependsOn (Y i) (S i : Set Site) := fun _ _ hh =>
    hd i fun u hu => hh _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν.free
  have hc' := limit_estimate (coupling_pos β).le
    (fun m => ⟨0, origin_mem m⟩) (C := fun _ => C) (fun _ => hC) ht
    (μ := fun i => volumeLaw β (D i) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (apart_family hx hr)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => hc.move_by (x i)) hy hl
  simp only [boxWord, Finset.abs_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc'
  exact hc'.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted_integral (hf i).1.abs (x i) (box (4 * r))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
