module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Weight

/-! Extending one side of the annulus adds a ferromagnetic factor
supported near that side. The prescribed field is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Sphere.Barrier.Shell (inside beyond inside_mono separated)
open Sphere.Barrier.Angle (aligned_comm aligned_mul aligned_extend)
open Critical.Cut (box_subset)

variable {Ω D : Finset Site} {a : Site → ℝ} {R : ℕ} {k : ℝ}

structure Annulus (Ω : Finset Site) (a : Site → ℝ) (k : ℝ) (R : ℕ) : Prop where
  contains : left R ⊆ Ω
  aligned : ∀ o : ↥Ω, Aligned (graph o (left R) a)
    (region Ω (inner R)) (region Ω (seam R)) k

theorem Annulus.aligned_inside (h : Annulus Ω a k R) (hR : 8 ≤ R) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (o : ↥Ω) (hD : D ⊆ Ω) (hl : left R ⊆ D) :
    Aligned (graph o (D ∩ box (8*R)) a) (inside Ω R) (region Ω (seam R)) k := by
  obtain ⟨Z,hZ,hz,he⟩ := graph_inside o (Finset.inter_subset_left.trans hD :
    D ∩ box (8*R) ⊆ Ω) ha (show 0 < R/8 by omega)
  have hx : (D ∩ box (8*R)) \ box (R/8) = left R := by
    ext x
    refine ⟨fun hm => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp
      (Finset.mem_sdiff.mp hm).1).2,(Finset.mem_sdiff.mp hm).2⟩,fun hm => ?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hl hm,(Finset.mem_sdiff.mp hm).1⟩,
      (Finset.mem_sdiff.mp hm).2⟩
  have hd : Disjoint (region Ω (seam R)) (inside Ω R) := by
    refine region_disjoint (Finset.disjoint_left.mpr fun _ hs hr => ?_)
    exact (Finset.mem_sdiff.mp hs).2 (box_subset (by omega) hr)
  rw [he,hx]
  refine aligned_comm (aligned_mul (graph_ferro o _ ha) hZ hk hd
    (hz.mono (inside_mono (by omega))) (aligned_comm ?_))
  exact aligned_extend (graph_support o h.contains a) (region_mono Finset.inter_subset_left)
    (fun _ hi hl => mem_region.mpr (Finset.mem_inter.mpr ⟨mem_region.mp hi,mem_region.mp hl⟩))
    (h.aligned o)

theorem Annulus.aligned_outside (h : Annulus Ω a k R) (hR : 0 < R) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (o : ↥Ω) (hD : D ⊆ Ω) (hl : D ∩ box (8*R) = left R) :
    Aligned (graph o D a) (beyond Ω (8*R-1)) (region Ω (inner R)) k ∧
    ∃ Z : Reading ↥Ω, Ferro Z ∧ Supported (beyond Ω (8*R-1)) Z ∧
      graph o D a = graph o (left R) a * Z := by
  obtain ⟨Z,hZ,hz,he⟩ := graph_outside o hD ha (show 0 < 8*R by omega)
  rw [hl] at he
  refine ⟨?_,Z,hZ,hz,he⟩
  have hd : Disjoint (region Ω (inner R)) (beyond Ω (8*R-1)) :=
    Disjoint.mono_left ((region_mono Finset.inter_subset_left :
      region Ω (inner R) ⊆ inside Ω R).trans (inside_mono (by omega))) (separated Ω _)
  rw [he]
  refine aligned_comm (aligned_mul (graph_ferro o _ ha) hZ hk hd hz (aligned_comm ?_))
  refine aligned_extend (graph_support o h.contains a) ?_ ?_ (aligned_comm (h.aligned o))
  · intro i hi
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨i.property,(Finset.mem_sdiff.mp (mem_region.mp hi)).2⟩)
  · intro i hi hl
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (mem_region.mp hl)).1,(Finset.mem_sdiff.mp (mem_region.mp hi)).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
