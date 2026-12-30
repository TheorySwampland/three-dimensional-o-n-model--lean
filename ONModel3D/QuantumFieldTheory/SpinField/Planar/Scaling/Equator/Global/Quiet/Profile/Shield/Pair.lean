module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Gate

/-! A pair of annuli supplies a covariance transfer across the common
cut. The output has the reference law of the next inner cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Pressure
open Sphere.Barrier.Shell (inside beyond inside_mono beyond_anti separated wall disjoint)
open Critical.Cut (box_subset)

variable {Ω D : Finset Site} {a : Site → ℝ} {R : ℕ} {k : ℝ}

private theorem next_band (h : Annulus Ω a k (64*R)) :
    ((Ω \ box (8*R)) ∩ box (8*(1024*R))) ∩ box (8*(64*R)) = left (64*R) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hm,hn⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hn,fun he => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).1).2
      (box_subset (by omega) he)⟩
  · intro hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨h.contains hx,fun he => hn (box_subset (by omega) he)⟩,box_subset (by omega) hm⟩,hm⟩

theorem annular_gate (o : ↥Ω) (hR : 8 ≤ R) (ha : 0 ≤ a) (hk : 1 < k)
    (hr : Annulus Ω a k R) (hs : Annulus Ω a k (64*R))
    (hD : D ⊆ Ω) (hu : Ω \ box (R/8) ⊆ D) :
    Gate (graph o D a) (graph o (D ∩ box (8*R)) a)
      (graph o ((Ω \ box (8*R)) ∩ box (8*(1024*R))) a) (graph o (Ω \ box (8*R)) a)
      (inside Ω R) (beyond Ω (512*R-1)) (inside Ω (1024*R)) k := by
  let H := (Ω \ box (8*R)) ∩ box (8*(1024*R))
  have hh : H ⊆ Ω := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hl : left R ⊆ D := fun _ h => hu (Finset.mem_sdiff.mpr
    ⟨hr.contains h,(Finset.mem_sdiff.mp h).2⟩)
  have hj : D \ box (8*R) = Ω \ box (8*R) := by
    refine Finset.Subset.antisymm (Finset.sdiff_subset_sdiff hD (Finset.Subset.refl _)) ?_
    intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mpr
      ⟨hm,fun h => hn (box_subset (by omega) h)⟩),hn⟩
  have h₁ := hr.aligned_inside hR ha (zero_le_one.trans hk.le) o hD hl
  obtain ⟨h₂,Z,hZ,hz,hz'⟩ := hs.aligned_outside (by omega) ha (zero_le_one.trans hk.le) o
    hh (next_band hs)
  rw [show 8*(64*R) = 512*R by omega] at h₂ hz
  obtain ⟨M,hM,hm,hM'⟩ := graph_split o hD a (by omega : 0 < 8*R)
  obtain ⟨E,hE,he,hE'⟩ := graph_outside o (Finset.sdiff_subset : Ω \ box (8*R) ⊆ Ω)
    ha (by omega : 0 < 8*(1024*R))
  have hq : graph o D a = graph o (D ∩ box (8*R)) a * graph o H a * M * E := by
    rw [hM',hj,hE',mul_right_comm _ M E,mul_assoc _ (graph o H a) E]
  have hA : Supported (inside Ω (8*R)) (graph o (D ∩ box (8*R)) a) :=
    (graph_support o (Finset.inter_subset_left.trans hD) a).mono (region_mono Finset.inter_subset_right)
  have hB : Supported (beyond Ω (8*R)) (graph o H a) :=
    (graph_support o hh a).mono (region_mono Finset.inter_subset_left)
  have hc : Supported (inside Ω (1024*R)) (graph o (left (64*R)) a) :=
    (graph_support o hs.contains a).mono
      (region_mono (Finset.sdiff_subset.trans (box_subset (by omega))))
  have hJ : region Ω (inner (64*R)) ⊆ beyond Ω (8*R) := by
    intro i hi
    exact mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (mem_region.mp hi)).2).2
        (box_subset (by omega) h)⟩)
  rw [hE']
  exact gate (separated Ω (8*R)) (graph_ferro _ _ ha) (graph_ferro _ _ ha) hM hE hZ hA hB
    (hm.mono (wall Ω (by omega : 0 < R))) (he.mono (beyond_anti (by omega))) hz hc
    (inside_mono (by omega)) (beyond_anti (by omega)) (region_mono Finset.sdiff_subset) hJ
    (inside_mono (by omega)) (region_mono (Finset.inter_subset_left.trans (box_subset (by omega))))
    (disjoint Ω (by omega : 0 < R)) hk h₁ h₂ hq hz'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
