module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Joint comparison inside a fixed enclosing free cube. The radii of
the smaller cubes may be different, with their locations retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Finset NonGaussian QFTInfra.Foundation MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Prediction

variable {I : Type} [Fintype I] {m : ℕ} {C : ℝ}
  {z : I → Site} {r : I → ℕ} {F : I → Observable}

def Inside (m : ℕ) (z : I → Site) (r : I → ℕ) : Prop :=
  ∀ i, ‖z i‖ + 4 * (r i : ℝ) + 1 ≤ m

omit [Fintype I] in
theorem Inside.move_le (h : Inside m z r) (i : I) {n : ℕ} (hn : n ≤ 4 * r i) :
    move (z i) (box n) ⊆ box (m - 1) := by
  intro u hu
  have hh : ‖u - z i‖ ≤ ↑(4 * r i : ℕ) := mem_box_norm.mp
    (Cut.box_subset hn ((mem_move (z i) _).mp (by simpa using hu)))
  have h1 := h i
  have hm : 1 ≤ m := by
    have : 1 ≤ (m : ℝ) := by
      linarith only [h1,norm_nonneg (z i),Nat.cast_nonneg (α := ℝ) (r i)]
    exact_mod_cast this
  rw [mem_box_norm,Nat.cast_sub hm,Nat.cast_one]
  push_cast at hh
  have h2 := norm_add_le (u - z i) (z i)
  rw [sub_add_cancel] at h2
  linarith only [hh,h1,h2]

theorem free_wall (hC : 0 < C) (hr : ∀ i, 0 < r i)
    (hc : ∀ i, Cost betaChi (box (4 * r i)) (box (r i)) (cubeWall (4 * r i)) C)
    (hz : Prediction.Apart z r) (hm : Inside m z r)
    (hf : ∀ i, IsBoundedObservable (F i))
    (hd : ∀ i, DependsOn (F i) (cubeWall (r i) : Set Site)) :
    (∫ σ, ∏ i, |F i (shift (z i) σ)| ∂(freeCube m).toMeasure) ≤
      ∏ i, C * ∫ σ, |F i σ| ∂(freeCube (r i)).toMeasure := by
  let S := fun i => move (z i) (box (r i))
  let Y := fun i σ => F i (shift (z i) σ)
  have hy (i) : IsBoundedObservable (Y i) := (hf i).translate (z i)
  have hl (i) : DependsOn (Y i) (S i : Set Site) := fun _ _ hh =>
    hd i fun u hu => hh _ ((mem_move _ _).mpr (Finset.mem_sdiff.mp hu).1)
  have fam : Family (box (4*m)) (fun i => move (z i) (box (4 * r i)))
      S (fun i => move (z i) (cubeWall (4*r i))) :=
    ⟨fun i => (hm.move_le i le_rfl).trans (Cut.box_subset (by omega)),
      Prediction.disjoint hz,fun _ => map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => map_subset_map.mpr sdiff_subset,
      fun i => (disjoint_map _).mpr (cube_disjoint (hr i)),
      fun i => inter_subset_left.trans (moved_inside _ (by have := hr i; omega))⟩
  have h := fam.bounded_estimate NonGaussian.Threshold.betaChi_pos.le
    ⟨0,origin_mem _⟩ (C := fun _ => C) (fun _ => hC)
    (fun i => (hc i).move_by (z i)) hy hl
  rw [prod_mul_distrib]
  exact h.trans_eq (congrArg (_ * ·) (prod_congr rfl fun i _ =>
    shifted_integral (hf i).1.abs (z i) (box (4 * r i))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
