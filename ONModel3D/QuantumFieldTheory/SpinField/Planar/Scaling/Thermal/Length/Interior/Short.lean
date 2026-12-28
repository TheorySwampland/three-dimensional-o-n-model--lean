module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Drop

/-! One enlargement works in every free row, including for separation
one. This step uses the axial drop but no susceptibility comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Arrival Critical NonGaussian.Bridge NonGaussian.Bridge.Prediction
open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

variable {β : ℝ} {s t B N : ℕ} {x y z : Site} {q : ↥(box N) → ℝ}

theorem enlargement :
    ∃ B₀ : ℕ, 6 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ β ∈ Set.Ioc 0 betaChi, ∀ s : ℕ, 1 ≤ s →
      24 * axial (XY.freeState β) (B*s) ≤ axial (XY.freeState β) (9*s) := by
  obtain ⟨d,hd,h⟩ := Ratio.Window.drop (by norm_num : (0 : ℝ) < 24)
  refine ⟨d*9,by omega,fun B hB β hb s hs => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ((free_regular hb).axial_antitone ?_)
    (by norm_num)) (h (Return.Active.of_mem hb) (9*s) (by omega))
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hB

theorem residual (hb : β ∈ Set.Ioc 0 betaChi) (hq : Linear.Clear q z t)
    (a b : ↥(box N)) (ha : cube z (3*s) a) (hb' : cube z (3*s) b) (ht : 6*s ≤ t) :
    spinTwoPoint (XY.freeState β) (b.val-a.val) ≤
      response (freeGraph hb.1.le (box N)) q a b + 12 * axial (XY.freeState β) t := by
  have hsub : region z t ⊆ box N := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact hq.room v hv
  have hr : restrictRadii (box N) (region z t) ≤ q := by
    intro u
    rw [restrictRadii]
    split
    · next hu => exact (hq.intact _ (mem_region.mp hu)).ge
    · exact hq.nonneg u
  have hst := region_mono z (show 3*s ≤ t by omega)
  have ha' := hst (mem_region.mpr ha)
  have hb'' := hst (mem_region.mpr hb')
  have hm := response_mono (freeGraph hb.1.le (box N)) hr a b
  rw [restricted_response _ hsub a b ha' hb''] at hm
  exact (cut hb ⟨a.val,ha'⟩ ⟨b.val,hb''⟩ ha hb' (by omega)).trans (add_le_add_left hm _)

theorem short (hb : β ∈ Set.Ioc 0 betaChi) (hq : Linear.Clear q z (11*t))
    (ht : 6*s ≤ t) (hd : 24 * axial (XY.freeState β) t ≤ axial (XY.freeState β) (9*s))
    (hx : x ∈ box (3*t)) (hy : y ∈ box (3*t)) (hxy : y-x ∈ box (3*s)) :
    axial (XY.freeState β) (9*s) / 2 ≤
      response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y) := by
  have hs : Linear.Clear q (z+x) t := by
    apply hq.shift
    exact (add_le_add (mem_box_norm.mp hx) le_rfl).trans (by
      exact_mod_cast (show 3*t + t ≤ 11*t by omega))
  have hf (w : Site) (hw : w ∈ box (3*t)) : z+w ∈ box N :=
    hq.room _ (Cut.box_subset (by omega) hw)
  have ha : cube (z+x) (3*s) (place N z x) := by
    rw [cube,place_eq hf _ hx,sub_self]
    simp [mem_box_norm]
  have hb' : cube (z+x) (3*s) (place N z y) := by
    rwa [cube,place_eq hf _ hy,add_sub_add_left_eq_sub]
  have hu := residual hb hs _ _ ha hb' ht
  rw [place_eq hf _ hx,place_eq hf _ hy,add_sub_add_left_eq_sub] at hu
  have hl : axial (XY.freeState β) (9*s) ≤ spinTwoPoint (XY.freeState β) (y-x) :=
    (Return.Active.of_mem hb).magnetic_order.axis_le
      ((NonGaussian.Charge.Cube.l1_le hxy).trans (by omega))
  linarith only [hl,hu,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
