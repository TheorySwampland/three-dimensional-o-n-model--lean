module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Soft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Model
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# The two sides of the punctured annulus

The inner graph includes all bonds in the interface. The outer graph
uses exactly the remaining bonds of the ambient free volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open Critical.Cut (box_subset)

variable {R : ℕ} {w : Site → ℝ}

def right (R : ℕ) : Finset Site := volume R \ box (8*R-1)

def remainder (R : ℕ) : ↥(incidentBonds (volume R)) → ℝ :=
  XY.freeCoupling betaChi (volume R) (volume R) - XY.freeCoupling betaChi (left R) (volume R)

def outside (o : ↥(volume R)) : Reading ↥(volume R) :=
  Twist.graphWeight (first o) (last o) (remainder R)

theorem left_subset (R : ℕ) : left R ⊆ volume R :=
  Finset.sdiff_subset_sdiff (box_subset (by omega)) (Finset.Subset.refl _)

theorem inner_subset (R : ℕ) : inner R ⊆ volume R :=
  Finset.inter_subset_right.trans (left_subset R)

theorem outer_subset (R : ℕ) : outer R ⊆ right R :=
  Finset.subset_iff.mpr fun _ h =>
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨box_subset (by omega) (Finset.mem_sdiff.mp h).1,
        fun e => (Finset.mem_sdiff.mp h).2 (box_subset (by omega) e)⟩,
        fun e => (Finset.mem_sdiff.mp h).2 (box_subset (by omega) e)⟩

theorem middle_subset (R : ℕ) : middle R ⊆ left R :=
  Finset.sdiff_subset_sdiff (box_subset (by omega)) (box_subset (by omega))

theorem outer_disjoint (R : ℕ) : Disjoint (outer R) (seam R) :=
  Finset.disjoint_left.mpr fun _ ho hs =>
    (Finset.mem_sdiff.mp ho).2 (box_subset (by omega) (Finset.mem_sdiff.mp hs).1)

theorem separated (R : ℕ) :
    Disjoint (region (volume R) (left R) \ region (volume R) (seam R))
      (region (volume R) (right R) \ region (volume R) (seam R)) := by
  refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
  obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp h₁
  have hr := mem_region.mp (Finset.mem_sdiff.mp h₂).1
  exact hn (mem_region.mpr (Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp (mem_region.mp hl)).1, (Finset.mem_sdiff.mp hr).2⟩))

theorem remainder_nonneg (R : ℕ) : 0 ≤ remainder R :=
  sub_nonneg.mpr (XY.freeCoupling_le betaChi_pos.le le_rfl (left_subset R))

theorem remainder_le (R : ℕ) :
    remainder R ≤ XY.freeCoupling betaChi (volume R) (volume R) :=
  sub_le_self _ (XY.freeCoupling_nonneg betaChi_pos.le _ _)

theorem field_ferro {Ω : Finset Site} (hw : ∀ x, 0 ≤ w x) : Ferro (field (Ω := Ω) w) := by
  have he : field (Ω := Ω) w = XY.angleWeight XY.evaluation (fun i : ↥Ω => w i.val) 1 := by
    funext z
    simp only [field, XY.angleWeight, Pi.one_apply, mul_one]
    rfl
  rw [he]
  exact .charges _ fun _ => hw _

theorem source_ferro (o : ↥(volume R)) (hw : ∀ x, 0 ≤ w x) : Ferro (source o w) :=
  (Ferro.graph _ _ (XY.freeCoupling_nonneg betaChi_pos.le _ _)).mul (field_ferro hw)

theorem outside_ferro (o : ↥(volume R)) : Ferro (outside o) :=
  Ferro.graph _ _ (remainder_nonneg _)

theorem weight_eq (o : ↥(volume R)) (w : Site → ℝ) :
    source o w * outside o = induced betaChi o (volume R) * field w := by
  funext z
  simp only [source, outside, induced, Pi.mul_apply]
  rw [mul_right_comm, ← Twist.graphWeight_add, remainder, add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
