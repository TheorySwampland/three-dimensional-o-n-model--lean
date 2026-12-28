module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# Uniform comparison of nested free cubes

The only price for deleting all exterior bonds is the ratio of two
partition functions on the smaller cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

theorem Family.bounded_estimate {K : Type} [Fintype K] {Ω : Finset Site}
    {D S T : K → Finset Site} (H : Family Ω D S T)
    {β : ℝ} (hβ : 0 ≤ β) (o : ↥Ω) {C : K → ℝ}
    (hC : ∀ k, 0 < C k) (hc : ∀ k, Cost β (D k) (S k) (T k) (C k))
    {F : K → Observable} (hf : ∀ k, IsBoundedObservable (F k))
    (hd : ∀ k, DependsOn (F k) (S k : Set Site)) :
    (∫ σ, ∏ k, |F k σ| ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) ≤
      (∏ k, C k) * ∏ k, ∫ σ, |F k σ| ∂(volumeLaw β (D k) 0 (exterior 0)).toMeasure :=
  bounded_comparison _ _ (fun k => (S k : Set Site))
    (fun _ => H.estimate hβ o hC hc) _ hf hd

theorem cube_inside {m : ℕ} (hm : 0 < m) :
    neighborhood (box m \ cubeWall m) ⊆ box m := by
  have he : box m \ cubeWall m = box (m - 1) := by
    ext x
    simp only [cubeWall, Finset.mem_sdiff]
    have hx : x ∈ box (m - 1) → x ∈ box m := fun h =>
      Critical.Cut.box_subset (Nat.sub_le _ _) h
    tauto
  rw [he]
  exact (Critical.Activation.neighborhood_box _).trans (Critical.Cut.box_subset (by omega))

theorem cube_disjoint {r : ℕ} (hr : 0 < r) : Disjoint (box r) (cubeWall (4 * r)) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Critical.Cut.box_subset (by omega) hx)

theorem origin_mem (m : ℕ) : (0 : Site) ∈ box m := by
  simp [box, Fintype.mem_piFinset]

theorem cube_comparison {C : ℝ} {r k : ℕ} {X : Observable}
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hC : 0 < C) (hr : 0 < r) (hrk : r ≤ k)
    (hX : IsBoundedObservable X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, |X σ| ∂(freeCube k).toMeasure) ≤ C * ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  have H : Family (box (4 * k)) (fun _ : Unit => box (4 * r)) (fun _ => box r)
      (fun _ => cubeWall (4 * r)) :=
    ⟨fun _ => Critical.Cut.box_subset (by omega), fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => cube_disjoint hr, fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  simpa only [Fintype.prod_unique, freeCube] using
    H.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0, origin_mem _⟩
      (C := fun _ => C) (F := fun _ => X) (fun _ => hC) (fun _ => hc)
      (fun _ => hX) (fun _ => hdep)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
