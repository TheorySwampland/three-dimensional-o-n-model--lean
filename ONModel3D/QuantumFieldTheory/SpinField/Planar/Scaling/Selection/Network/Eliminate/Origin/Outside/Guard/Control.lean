module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Window

/-! The outer scale depends only on the error at the planar cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open MeasureTheory Filter StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Plane (layer)
open Equator.Prior (flat)
open Equator.Prior.Volume (mem_flat mem_layer)
open Equator.Prior.Square (shannon)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

theorem record_geometry {r M : ℕ} (hM : r+1 ≤ M) (H : ℕ) :
    let Y := box r
    let S := shell r M
    let Z := flat (layer M \ layer r)
    let X := flat (layer H \ layer M)
    (Y ∪ S ∪ Z) ⊆ box M ∧ Disjoint (box M) X ∧
      Disjoint (Z ∪ S) Y ∧ flat (layer M) ⊆ Y ∪ S ∪ Z := by
  intro Y S Z X
  have hy : Y ⊆ box M := box_mono (by omega)
  have hs : S ⊆ box M := (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (box_mono hM)
  have hz : Z ⊆ box M := flat_subset M r
  refine ⟨Finset.union_subset (Finset.union_subset hy hs) hz,disjoint_outer M H,
    Finset.disjoint_union_left.mpr ⟨(disjoint_outer r M).symm,
      Finset.sdiff_disjoint.mono_left Finset.sdiff_subset⟩,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  by_cases h : a ∈ layer r
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((mem_layer.mp (mem_flat.mpr h)).1))
  · exact Finset.mem_union_right _ (mem_flat.mpr (Finset.mem_sdiff.mpr ⟨ha,h⟩))

set_option maxHeartbeats 600000 in
theorem shielded_digits_at {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ M ≥ K*r, ∀ H ≥ M,
      let Y := box r
      let S := shell r M
      let Z := flat (layer M \ layer r)
      let X := flat (layer H \ layer M)
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop,
        UniqueCFT.Entropy.cmi (shannon (encoded ν)) (bits k (Y ∪ S)) (bits k Z) (bits k X) ≤ δ ∧
        UniqueCFT.Entropy.cmi (shannon (encoded ν)) (bits k Y) (bits k (Z ∪ S)) (bits k X) ≤ ε := by
  obtain ⟨K,hK,h⟩ := shielded_digits hν hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hr hr₁
  intro M hM H hH Y S Z X ε hε
  have hbox : r+1 ≤ M :=
    (show r+1 ≤ 2*r by omega).trans ((Nat.mul_le_mul_right r hK).trans hM)
  obtain ⟨hW,hX,hd,_⟩ := record_geometry hbox H
  have hSX : Disjoint (Z ∪ S) X :=
    hX.mono_left (Finset.union_subset (Finset.subset_union_right.trans hW)
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans hW)))
  have hYX : Disjoint Y X :=
    hX.mono_left (Finset.subset_union_left.trans (Finset.subset_union_left.trans hW))
  have hz : Layer.cmi ν (Z ∪ S) Y X = 0 := exact_wall hν (by omega)
  have hl := (digit_limit hν hd hSX hYX).eventually_le_const (show Layer.cmi ν (Z ∪ S) Y X < ε by
    rwa [hz])
  exact ((hr M hM H hH).mono fun _ hk => hk.1).and hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
