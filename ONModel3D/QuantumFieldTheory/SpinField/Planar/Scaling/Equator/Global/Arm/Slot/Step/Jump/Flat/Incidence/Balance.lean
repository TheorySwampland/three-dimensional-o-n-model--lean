module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Coordinate
import Mathlib.Tactic.Linarith

/-! Horizontal flux through the joined front. The lower affine reading
and the full upper reading add to the strip rate at their combined width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

def splice (m A : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  if y ≤ 0 then -A - m*y else f y

theorem down_splice (T m A : ℝ) (hf : Profile H f) :
    Profile (H - -T) (down H (splice m A f)) := by
  have hm : Measurable (splice m A f) :=
    Measurable.ite (measurableSet_le measurable_id' measurable_const)
      (measurable_const.sub (measurable_const.mul measurable_id')) hf.1
  obtain ⟨P,hp⟩ := hf.2
  let L : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1 - p.2*H,p.2)
  refine ⟨down_measurable H hm,insert (A + m*H,-m) (P.image L),fun y hy => ?_⟩
  unfold down splice
  rcases le_or_gt (H-y) 0 with h|h
  · refine ⟨_,Finset.mem_insert_self _ _,?_⟩
    rw [ite_eq_left h]
    ring

  obtain ⟨p,hp',he⟩ := hp _ ⟨h,sub_lt_self H hy.1⟩
  refine ⟨L p,Finset.mem_insert_of_mem (Finset.mem_image_of_mem L hp'),?_⟩
  rw [ite_eq_right h.not_ge,he]
  unfold L
  ring

theorem base (hs : StripEntropy S b) (hT : 0 < T) (m A : ℝ) :
    (∫ y in Ioo (-T) 0, pBase S T m A y) = stripRate S T := by
  have hp : Profile (0 - -T) (down 0 (fun y => -A - m*y)) := by
    convert Profile.affine (0 - -T) A (-m) using 1
    ext y
    unfold down
    ring
  refine Eq.trans ?_ (show stripRate S (0 - -T) = stripRate S T by simp)
  refine rate hs (neg_lt_zero.mpr hT) hp (fun z _ => ?_)
  exact and_assoc.symm

theorem balance (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (hf : Profile H f) (m A : ℝ) :
    (∫ y in Ioo (-T) 0, pNeg S T H m A f y) +
    (∫ y in Ioo 0 H, pPos S T H m A f y) = stripRate S (T+H) := by
  let g := splice m A f
  let q := fun y => inside S (J T H m A f) (Complex.mk (g y) y)
  have hn : ∀ y ∈ Ioo (-T) 0, pNeg S T H m A f y = q y := by
    intro y hy
    simp only [pNeg,q,g,splice,ite_eq_left hy.2.le]
  have hh : ∀ y ∈ Ioo 0 H, pPos S T H m A f y = q y := by
    intro y hy
    simp only [pPos,q,g,splice,ite_eq_right hy.1.not_ge]
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_lt_zero.mpr hT).le).mpr
    ((integrable_pNeg hs.site T H m A hf.1 (-T) 0).congr_fun hn measurableSet_Ioo)
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hH.le).mpr
    ((integrable_pPos hs.site T H m A hf.1 0 H).congr_fun hh measurableSet_Ioo)
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have hi := (neg_lt_zero.mpr hT).trans hH
  rw [intervalIntegral.integral_of_le (neg_lt_zero.mpr hT).le,intervalIntegral.integral_of_le hH.le,
    intervalIntegral.integral_of_le hi.le] at he
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  rw [setIntegral_congr_fun measurableSet_Ioo hn,setIntegral_congr_fun measurableSet_Ioo hh,he,
    show T+H = H - -T by ring]
  refine rate hs hi (down_splice T m A hf) ?_
  intro z hz
  simp only [J,D,U,mem_union,mem_ofPred_eq,mem_Ioo,g,splice]
  rcases lt_or_gt_of_ne hz with ht|ht
  · simp only [ite_eq_left ht.le,ht.not_gt,false_and,or_false]
    exact ⟨fun h => ⟨⟨h.1,ht.trans hH⟩,h.2.2⟩,fun h => ⟨h.1.1,ht,h.2⟩⟩
  simp only [ite_eq_right ht.not_ge,ht.not_gt,false_and,and_false,false_or]
  exact ⟨fun h => ⟨⟨(neg_lt_zero.mpr hT).trans ht,h.2.1⟩,h.2.2⟩,fun h => ⟨ht,h.1.2,h.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
