module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Limit

/-! The planar shield and DLR wall bound the two finite-record informations together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory Filter StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Plane (layer)
open Equator.Prior (flat)
open Equator.Prior.Volume (mem_flat mem_layer flat_time)
open Equator.Prior.Square (shannon)
open Equator.Window.Ramp (cut neighbor_ball)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

def shell (r M : ℕ) : Finset Site :=
  (box (r+1) \ box r) \ flat (layer M \ layer r)

private theorem box_mono : Monotone box := monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ

private theorem flat_subset (m n : ℕ) : flat (layer m \ layer n) ⊆ box m := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_layer.mp (mem_flat.mpr (Finset.mem_sdiff.mp ha).1)).1

private theorem disjoint_outer (m n : ℕ) : Disjoint (box m) (flat (layer n \ layer m)) := by
  refine Finset.disjoint_left.mpr fun x hx h => ?_
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_sdiff.mp ha).2 (mem_flat.mp (mem_layer.mpr ⟨hx,rfl⟩))

private theorem centered (A : Finset Site) : move 0 A = A := by
  ext x
  simpa using mem_move (Λ := A) 0 x

theorem exact_wall {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {r M H : ℕ} (hM : r ≤ M) :
    Layer.cmi ν (flat (layer M \ layer r) ∪ shell r M) (box r) (flat (layer H \ layer M)) = 0 := by
  apply cut hν ((disjoint_outer M H).mono_left (box_mono hM))
  have h := neighbor_ball 0 r
  rw [centered,centered] at h
  refine h.trans fun x hx => ?_
  by_cases hb : x ∈ box r
  · exact Finset.mem_union_right _ hb
  apply Finset.mem_union_left
  by_cases hz : x ∈ flat (layer M \ layer r)
  · exact Finset.mem_union_left _ hz
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hb⟩, hz⟩)

set_option maxHeartbeats 500000 in
theorem shielded_digits {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ M ≥ K*r, ∀ H ≥ M,
      let Y := box r
      let S := shell r M
      let Z := flat (layer M \ layer r)
      let X := flat (layer H \ layer M)
      ∀ᶠ k in atTop,
        UniqueCFT.Entropy.cmi (shannon (encoded ν)) (bits k (Y ∪ S)) (bits k Z) (bits k X) ≤ ε ∧
        UniqueCFT.Entropy.cmi (shannon (encoded ν)) (bits k Y) (bits k (Z ∪ S)) (bits k X) ≤ ε := by
  obtain ⟨K,hK,h⟩ := shield hν (half_pos hε)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hr hr₁
  intro M hM H hH Y S Z X
  have hbox : r+1 ≤ M :=
    (show r+1 ≤ 2*r by omega).trans ((Nat.mul_le_mul_right r hK).trans hM)
  have hY : Y ⊆ box (r+1) := box_mono (by omega)
  have hS : S ⊆ box (r+1) := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hZ : Z ⊆ box M := flat_subset M r
  have hZY : Disjoint Z Y := (disjoint_outer r M).symm
  have hZS : Disjoint Z S := Finset.sdiff_disjoint.symm
  have hSY : Disjoint S Y := Finset.sdiff_disjoint.mono_left Finset.sdiff_subset
  have hnear := Finset.union_subset hY hS
  have hX : Disjoint (box M) X := disjoint_outer M H
  have hnear' : Y ∪ S = box (r+1) \ Z := by
    ext x
    change x ∈ Y ∪ ((box (r+1) \ Y) \ Z) ↔ x ∈ box (r+1) \ Z
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hy | ⟨⟨hx,_⟩,hz⟩)
      · exact ⟨hY hy,Finset.disjoint_left.mp hZY.symm hy⟩
      · exact ⟨hx,hz⟩
    · rintro ⟨hx,hz⟩
      by_cases hy : x ∈ Y
      · exact Or.inl hy
      · exact Or.inr ⟨⟨hx,hy⟩,hz⟩
  have hleft := digit_limit hν (Finset.disjoint_union_right.mpr ⟨hZY,hZS⟩)
    (hX.mono_left hZ) (hX.mono_left (hnear.trans (box_mono hbox)))
  have hright := digit_limit hν (Finset.disjoint_union_left.mpr ⟨hZY,hSY⟩)
    (hX.mono_left (Finset.union_subset hZ (hS.trans (box_mono hbox))))
    (hX.mono_left (hY.trans (box_mono hbox)))
  have hlt : Layer.cmi ν Z (Y ∪ S) X < ε := by
    rw [hnear']
    exact (hr M hM H hH).trans_lt (half_lt_self hε)
  have hzero : Layer.cmi ν (Z ∪ S) Y X = 0 := exact_wall hν (by omega)
  exact (hleft.eventually_le_const hlt).and (hright.eventually_le_const (by rw [hzero]; exact hε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
