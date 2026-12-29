module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Cut

/-! The inner and outer weights have the same pressure caps after
adding arbitrary nonnegative fields and bonds at the retained ends.
All alignments are on one angle space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k : ℝ}
    {R n : ℕ} {Ω D H : Finset Site} {a b c w v : Site → ℝ}
    {o : ↥Ω} {F G W A E : Reading ↥Ω}

theorem Dose.inside (hw : Dose ν K k R w) (hR : 8 ≤ R) (hk : 0 ≤ k)
    (hΩ : Pressure.volume R ⊆ Ω) (o : ↥Ω) (hD : D ⊆ Ω) (hl : left R ⊆ D)
    (ha : 0 ≤ a) (h : ∀ x ∉ box R, a x = 0) :
    Aligned (weight o (D ∩ box (8*R)) (a+w)) (Shell.inside Ω R) (region Ω (seam R)) k := by
  obtain ⟨Z,hZ,hz,he⟩ := Cut.inside o (Finset.inter_subset_left.trans hD :
    D ∩ box (8*R) ⊆ Ω) (by omega : 0 < R/8)
  have hx : (D ∩ box (8*R)) \ box (R/8) = left R := by
    ext x
    refine ⟨fun hm => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp
      (Finset.mem_sdiff.mp hm).1).2,(Finset.mem_sdiff.mp hm).2⟩,fun hm => ?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hl hm,(Finset.mem_sdiff.mp hm).1⟩,
      (Finset.mem_sdiff.mp hm).2⟩
  have hb : weight o (D ∩ box (8*R)) (a+w) = weight o (left R) w * (Z * field a) := by
    rw [weight,he,hx,field_add,weight]
    ac_rfl
  have hd : Disjoint (region Ω (seam R)) (Shell.inside Ω R) := by
    refine region_disjoint (Finset.disjoint_left.mpr fun _ hs hr => ?_)
    exact (Finset.mem_sdiff.mp hs).2 (box_subset (by omega) hr)
  rw [hb]
  refine Angle.aligned_comm (Angle.aligned_mul (lift_ferro hw.1 o)
    (hZ.mul (field_ferro ha)) hk hd (Angle.product (hz.mono (inside_mono (by omega)))
      (field_supported Ω h)) (Angle.aligned_comm ?_))
  exact Angle.aligned_extend (lift_support hΩ hw.1 o) (region_mono Finset.inter_subset_left)
    (fun _ hi hl => mem_region.mpr (Finset.mem_inter.mpr ⟨mem_region.mp hi,mem_region.mp hl⟩))
    (lift (by omega) hΩ hw.1 hw.2 o)

theorem Dose.outside (hw : Dose ν K k R w) (hR : 0 < R) (hk : 0 ≤ k)
    (hΩ : Pressure.volume R ⊆ Ω) (o : ↥Ω) (hD : D ⊆ Ω) (hl : D ∩ box (8*R) = left R)
    (hb : 0 ≤ b) (h : ∀ x ∈ box (8*R-1), b x = 0) :
    Aligned (weight o D (w+b)) (beyond Ω (8*R-1)) (region Ω (inner R)) k ∧
    ∃ Z : Reading ↥Ω, Ferro Z ∧ Supported (beyond Ω (8*R-1)) Z ∧
      weight o D (w+b) = weight o (left R) w * Z := by
  obtain ⟨Z,hZ,hz,he⟩ := Cut.outside o hD (by omega : 0 < 8*R)
  have hx : weight o D (w+b) = weight o (left R) w * (Z * field b) := by
    rw [weight,he,hl,field_add,weight]
    ac_rfl
  have hs := Angle.product hz (field_beyond Ω h)
  have hf := hZ.mul (field_ferro hb)
  refine ⟨?_,Z * field b,hf,hs,hx⟩
  have hd : Disjoint (region Ω (inner R)) (beyond Ω (8*R-1)) :=
    Disjoint.mono_left ((region_mono Finset.inter_subset_left :
      region Ω (inner R) ⊆ Shell.inside Ω R).trans (inside_mono (by omega))) (separated Ω _)
  rw [hx]
  refine Angle.aligned_comm (Angle.aligned_mul (lift_ferro hw.1 o)
    hf hk hd hs (Angle.aligned_comm ?_))
  refine Angle.aligned_extend (lift_support hΩ hw.1 o) ?_ ?_
    (Angle.aligned_comm (lift hR hΩ hw.1 hw.2 o))
  · intro i hi
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨i.property,(Finset.mem_sdiff.mp (mem_region.mp hi)).2⟩)
  · intro i hi hl
    exact mem_region.mpr (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (mem_region.mp hl)).1,(Finset.mem_sdiff.mp (mem_region.mp hi)).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
