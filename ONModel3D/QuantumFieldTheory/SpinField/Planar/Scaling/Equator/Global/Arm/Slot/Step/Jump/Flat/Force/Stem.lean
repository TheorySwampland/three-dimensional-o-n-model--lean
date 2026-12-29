module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {T R H L : ℝ}

def turn (R : ℝ) (z : ℂ) := Complex.mk (R/2 + z.im) (-z.re)

theorem turn_rigid (R : ℝ) : Front.Rigid (turn R) := by
  refine ⟨(R/2:ℝ),-Circle.exp (Real.pi/2),fun z => ?_⟩
  apply Complex.ext <;> simp [turn,rotation_apply,Circle.coe_neg,Circle.coe_exp]

def flank (R H L : ℝ) := {z : ℂ | z.re ∈ Ioo (-R) L ∧ z.im ∈ Ico 0 H}

theorem window_flank (R H L : ℝ) : Sweep.Window (flank R H L) := by
  refine ⟨(Complex.measurable_re measurableSet_Ioo).inter
    (Complex.measurable_im measurableSet_Ico),
    isBounded_iff_forall_norm_le.mpr ⟨max R L + H,?_⟩⟩
  rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans hx.le,hx'.le.trans (le_max_right _ _)⟩
  rw [abs_of_nonneg hy]
  exact hy'.le

theorem stem_le (hs : Submodular S) (ht : TranslationInvariant S)
    (hr : 0 < R) (hT : 2*R < T) (hl : R < L) :
    charge S (stem T R) (cutD T L ∪ tip R) (cutZ H R L) ≤
      charge S (Erase.Y (T-R/2) (R/2) R)
        (Erase.D_H (T-R/2) (R/2) (R/2) 0 R L) (Erase.U (R/2) (H+R/2) R L) := by
  have hz := window_cutZ H R L hr
  have hw := window_stem T R
  have hd := (window_cutD T L).union (window_tip R)
  have hv := window_flank R H L
  have he : cutZ H R L ∪ flank R H L = flank R H L := by
    exact union_eq_self_of_subset_left fun z hz =>
      ⟨⟨by linarith only [hr,hz.1.1],hz.2⟩,hz.1.2.1.le,hz.1.2.2⟩
  have hc : Disjoint (stem T R) (flank R H L) := by
    apply disjoint_left.mpr
    exact fun _ h h' => h'.2.1.not_gt (h.2.2.trans (neg_neg_of_pos hr))
  have ha := Slot.chain S hw hd hz hv
  rw [he] at ha
  refine (le_trans (le_add_of_nonneg_right (Slot.charge_nonneg hs hw hv hc)) ha.ge).trans_eq ?_
  refine rigid_charge ht (turn_rigid R) hw hd hv
    (Erase.window_Y ..) (Erase.window_D_H ..) (Erase.window_U ..) ?_ ?_ ?_
  · filter_upwards with z
    simp only [stem,turn,Erase.Y,mem_ofPred_eq,mem_Ioc,mem_Ioo,mem_Ico]
    grind
  · filter_upwards with z
    simp only [cutD,D,tip,turn,Erase.D_H,Erase.D,Erase.height,mem_inter_iff,mem_union,
      mem_ofPred_eq,mem_Ioc,mem_Ico]
    split <;> grind
  filter_upwards with z
  simp only [flank,turn,Erase.U,mem_ofPred_eq,mem_Ioo,mem_Ico]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
