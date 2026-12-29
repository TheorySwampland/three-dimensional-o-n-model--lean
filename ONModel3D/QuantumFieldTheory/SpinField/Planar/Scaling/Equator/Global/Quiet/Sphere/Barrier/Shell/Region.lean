module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Two neighboring pressure annuli. The common cut has inner radius
eight times the first scale, exactly the hole of the next annulus.
The next observation window contains both. -/

@[expose] public section
noncomputable section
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

def inside (Ω : Finset Site) (R : ℕ) := region Ω (box R)

def beyond (Ω : Finset Site) (R : ℕ) := region Ω (Ω \ box R)

def weight (o : ↥Ω) (D : Finset Site) (a : Site → ℝ) : Reading ↥Ω :=
  induced betaChi o D * field a

def Dose (ν : ProbabilityMeasure (SpinConfiguration 2)) (K k : ℝ) (R : ℕ)
    (w : Site → ℝ) : Prop :=
  Profile ν K R w ∧ ∀ x : ↥(Pressure.volume R), Aligned (source x w)
    (region (Pressure.volume R) (inner R)) (region (Pressure.volume R) (seam R)) k

theorem ferro (o : ↥Ω) (D : Finset Site) (ha : 0 ≤ a) : Ferro (weight o D a) :=
  (Ferro.graph _ _ (XY.freeCoupling_nonneg betaChi_pos.le _ _)).mul (field_ferro ha)

theorem field_add (Ω : Finset Site) (a b : Site → ℝ) :
    field (Ω := Ω) (a+b) = field a * field b := by
  funext z
  simp only [Pressure.field,Pi.add_apply,add_mul,Finset.sum_add_distrib,Real.exp_add,Pi.mul_apply]

theorem field_supported (Ω : Finset Site) (ha : ∀ x ∉ H, a x = 0) :
    Supported (region Ω H) (field (Ω := Ω) a) := by
  intro z y he
  refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i.val ∈ H
  · rw [he i (mem_region.mpr hi)]
  · rw [ha _ hi,zero_mul,zero_mul]

theorem weight_supported (o : ↥Ω) (hD : D ⊆ Ω) (hd : D ⊆ H) (ha : ∀ x ∉ H, a x = 0) :
    Supported (region Ω H) (weight o D a) := by
  have hx : Supported (region Ω D) (induced betaChi o D) := induced_depends betaChi o hD
  exact Angle.product (hx.mono (region_mono hd)) (field_supported Ω ha)

theorem field_beyond (Ω : Finset Site) (ha : ∀ x ∈ box R, a x = 0) :
    Supported (beyond Ω R) (field (Ω := Ω) a) := by
  intro z y he
  refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i.val ∈ box R
  · rw [ha _ hi,zero_mul,zero_mul]
  · rw [he i (mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,hi⟩))]

theorem inside_mono {r s : ℕ} (h : r ≤ s) : inside Ω r ⊆ inside Ω s :=
  region_mono (box_subset h)

theorem beyond_anti {r s : ℕ} (h : r ≤ s) : beyond Ω s ⊆ beyond Ω r :=
  region_mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (box_subset h))

theorem separated (Ω : Finset Site) (R : ℕ) : Disjoint (inside Ω R) (beyond Ω R) :=
  region_disjoint (Finset.disjoint_left.mpr fun _ hi ht => (Finset.mem_sdiff.mp ht).2 hi)

theorem disjoint (Ω : Finset Site) (hR : 0 < R) :
    Disjoint (inside Ω R ∪ beyond Ω (512*R-1))
      (region Ω (seam R) ∪ region Ω (inner (64*R))) := by
  have hs : inside Ω R ∪ beyond Ω (512*R-1) ⊆
      inside Ω (8*R-1) ∪ beyond Ω (64*R) :=
    Finset.union_subset_union (inside_mono (by omega)) (beyond_anti (by omega))
  have ht : region Ω (seam R) ∪ region Ω (inner (64*R)) ⊆
      inside Ω (64*R) ∩ beyond Ω (8*R-1) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp (mem_region.mp h)
      exact Finset.mem_inter.mpr ⟨mem_region.mpr (box_subset (by omega) hm),
        mem_region.mpr (Finset.mem_sdiff.mpr ⟨i.property,hn⟩)⟩
    · obtain ⟨hm,hn⟩ := Finset.mem_inter.mp (mem_region.mp h)
      exact Finset.mem_inter.mpr ⟨mem_region.mpr hm,mem_region.mpr
        (Finset.mem_sdiff.mpr ⟨i.property,fun hu => (Finset.mem_sdiff.mp hn).2
          (box_subset (by omega) hu)⟩)⟩
  exact Disjoint.mono hs ht (Finset.disjoint_union_left.mpr
    ⟨Disjoint.mono_right Finset.inter_subset_right (separated Ω _),
      Disjoint.mono_right Finset.inter_subset_left (separated Ω _).symm⟩)

theorem wall (Ω : Finset Site) (hR : 0 < R) :
    region Ω (cubeWall (8*R) ∪ cubeWall (8*R+1)) ⊆
      region Ω (seam R) ∪ region Ω (inner (64*R)) := by
  rw [region_union]
  refine Finset.union_subset_union (Finset.Subset.refl _) (region_mono ?_)
  intro x hx
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_inter.mpr ⟨box_subset (by omega) hm,Finset.mem_sdiff.mpr
    ⟨box_subset (by omega) hm,fun hu => hn (box_subset (by omega) hu)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
end
