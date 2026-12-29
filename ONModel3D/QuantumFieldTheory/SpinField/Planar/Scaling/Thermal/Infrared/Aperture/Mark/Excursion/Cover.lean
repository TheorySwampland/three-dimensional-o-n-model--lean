module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Shell

/-! First entrance into an exterior shell and the finite covering by
cubes. The perturbation may depend on the whole retained prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}
variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Current.Twist.Row.Aperture.Excursion (outside read terminal_le Clean)
open Critical (mem_box_norm)

theorem entered_dist {s : ↥(box N) → ℝ}
    (h : Entered G q (outside o r) x s) :
    dist x.val o ≤ (r:ℝ) + 1 := by
  obtain ⟨y,hy,he⟩ := h.adjacent
  have hy' : dist y.val o < r := lt_of_not_ge hy
  have hh : dist y.val x.val = 1 := by rw [dist_eq_norm,Linear.step_norm he]
  exact (dist_triangle_left _ _ y.val).trans (by linarith only [hy',hh])

private theorem shell (ha : ¬ outside o r a) {w : List ↥(box N)}
    (hw : Bridge.ordinary G q a b w ≠ 0) (he : ∃ x ∈ w, outside o r x) :
    ∃ y ∈ w, (r:ℝ) ≤ dist y.val o ∧ dist y.val o ≤ (r:ℝ) + 1 := by
  obtain ⟨z,hz,h⟩ := he
  obtain ⟨p,j,v,rfl,hj,hp,_⟩ :=
    (Height.first_of_forall (good := fun _ => True) hz h (by simp)).split
  obtain ⟨i,hi,he⟩ := ordinary_last_step (show a ≠ j from fun e => ha (e.symm ▸ hj)) hw
  have h₀ : dist i.val o < r := lt_of_not_ge (hp i hi)
  have h₁ : dist i.val j.val = 1 := by rw [dist_eq_norm,Linear.step_norm he]
  exact ⟨j,by simp,hj,(dist_triangle_left _ _ i.val).trans (by linarith only [h₀,h₁])⟩

theorem cover {B : ℕ} {C : ℝ≥0∞} (hq : 0 ≤ q) (ha : ¬ outside o r a)
    (ht : 1 ≤ t) (hs : 2*t ≤ r) (hB : 1 ≤ B) (hb : 2*r ≤ B*t)
    (F : Reading ↥(box N))
    (h : ∀ z : Site, (r:ℝ) ≤ dist z o + t → dist z o ≤ 2*r →
      read G q a b (cube z t) F ≤ C) :
    read G q a b (outside o r) F ≤ ENNReal.ofReal ((B:ℝ)^3) * C := by
  let S := (box (2*r)).filter fun v => (r:ℝ) ≤ ‖v‖ + t
  have hfin : ((box t).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpos : ((box t).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0,by simp [mem_box_norm]⟩).ne'
  apply (ENNReal.mul_le_mul_iff_right hpos hfin).mp
  calc
    _ ≤ ∑ u ∈ S, read G q a b (cube (o+u) t) F := by
      unfold Current.Twist.Row.Aperture.Excursion.read
      rw [← ENNReal.tsum_mul_left,← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_le_tsum fun w => ?_
      by_cases hw : Bridge.ordinary G q a b w = 0
      · have hz := terminal_le G hq a b (F := F) (C := ⊤) (fun _ _ _ => le_top) w
        rw [hw,mul_zero,nonpos_iff_eq_zero] at hz
        rw [hz,mul_zero,mul_zero]
        exact zero_le
      by_cases he : ∃ x ∈ w, outside o r x
      · obtain ⟨y,hy,hl,hu⟩ := shell τ ha hw he
        rw [dist_eq_norm] at hl hu
        rw [mark,ite_eq_left he,one_mul,← nsmul_eq_mul,← Finset.sum_const]
        refine Finset.sum_le_sum_of_injOn (fun v => y.val-o-v)
          (fun _ _ _ _ hv => sub_right_inj.mp hv) ?_ (fun v hv => ?_) (fun _ _ _ => zero_le)
        · intro u hu'
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu'
          have hv' := mem_box_norm.mp hv
          refine Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,?_⟩
          · push_cast
            have hh : (t:ℝ)+1 ≤ r := by exact_mod_cast (show t+1 ≤ r by omega)
            exact (norm_sub_le _ _).trans (by linarith only [hu,hv',hh])
          · exact hl.trans ((norm_le_norm_sub_add _ _).trans (add_le_add le_rfl hv'))
        have hm : cube (o + (y.val-o-v)) t y := by
          rw [cube,show y.val-(o+(y.val-o-v)) = v by abel]
          exact hv
        rw [mark,ite_eq_left (show ∃ j ∈ w, cube (o+(y.val-o-v)) t j from ⟨y,hy,hm⟩),one_mul]
      rw [mark,ite_eq_right he,zero_mul,mul_zero]
      exact zero_le
    _ ≤ S.card • C := by
      refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hu
      have hd : dist (o+u) o = ‖u‖ := by rw [dist_eq_norm,add_sub_cancel_left]
      exact h _ (hd.symm ▸ h₂) (by rw [hd]; simpa using mem_box_norm.mp h₁)
    _ ≤ _ := by
      rw [nsmul_eq_mul,← mul_assoc]
      refine mul_le_mul_left ?_ _
      have hc := (Nat.cast_le.mpr (Finset.card_le_card (show S ⊆ box (2*r) from Finset.filter_subset _ _))).trans
        (Linear.volume hB hb)
      have hn := ENNReal.ofReal_le_ofReal hc
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,mul_comm] at hn
      exact hn

variable {s : ℕ}

theorem clean_enter {p : ↥(box N) → ℝ} (he : Entered G 1 (outside o s) x p)
    (hs : 2*s ≤ r) : Clean p o r := by
  intro v hv
  have hs' : 2*(s:ℝ) ≤ r := by exact_mod_cast hs
  exact he.intact v (show (s:ℝ) ≤ dist v.val o by linarith only [hs',hv])
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
