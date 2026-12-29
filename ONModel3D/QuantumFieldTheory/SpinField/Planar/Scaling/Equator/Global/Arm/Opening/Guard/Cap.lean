module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The column across the two caps

Away from four crossing points the column meets either no record or a
complete slit. The parts of it near the crossing points lie in small cubes
and are added last. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Circle × ℂ} {J P Q A : Finset Site}
    {r s a e w κ ε c : ℝ}

/-- Heights of the points where the column meets the ends of the caps. -/
def crossing (a : ℝ) : Fin 4 → ℝ := ![1-a,-(1-a),1,-1]

/-- Part of P near one crossing point. -/
def knot (ω : Circle × ℂ) (r a κ : ℝ) (P : Finset Site) (k : Fin 4) : Finset Site :=
  P.filter fun x => |(spot ω x).im - crossing a k * r| < κ*r

/-- Part of P between the caps or beyond them. -/
def bare (ω : Circle × ℂ) (r a κ : ℝ) (P : Finset Site) : Finset Site :=
  P.filter fun x => |(spot ω x).im| ≤ (1-a-κ)*r ∨ (1+κ)*r ≤ |(spot ω x).im|

/-- Part of P well inside the caps. -/
def covered (ω : Circle × ℂ) (r a κ : ℝ) (P : Finset Site) : Finset Site :=
  P.filter fun x => (1-a+κ)*r ≤ |(spot ω x).im| ∧ |(spot ω x).im| ≤ (1-κ)*r

theorem parts (ω : Circle × ℂ) (r a κ : ℝ) (P : Finset Site) :
    P ⊆ bare ω r a κ P ∪ covered ω r a κ P ∪ Finset.univ.biUnion (knot ω r a κ P) := by
  intro x hx
  by_contra h
  simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,bare,covered,knot,
    Finset.mem_filter,hx,not_or,not_exists,not_and,not_le,not_lt] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have k₀ := h₄ 0
  have k₁ := h₄ 1
  have k₂ := h₄ 2
  have k₃ := h₄ 3
  simp only [crossing,Matrix.cons_val] at k₀ k₁ k₂ k₃
  rcases le_total 0 (spot ω x).im with hs|hs
  · rw [abs_of_nonneg hs] at h₁ h₂ h₃
    have l₀ : (1-a+κ)*r ≤ (spot ω x).im := by
      rcases le_abs.mp k₀ with h|h <;> linarith only [h,h₁]
    have l₁ := h₃ l₀
    rcases le_abs.mp k₂ with h|h <;> linarith only [h,h₂,l₁]
  rw [abs_of_nonpos hs] at h₁ h₂ h₃
  have l₀ : (1-a+κ)*r ≤ -(spot ω x).im := by
    rcases le_abs.mp k₁ with h|h <;> linarith only [h,h₁]
  have l₁ := h₃ l₀
  rcases le_abs.mp k₃ with h|h <;> linarith only [h,h₂,l₁]

theorem im_le (ω : Circle × ℂ) (x y : Site) : |(spot ω x).im - (spot ω y).im| ≤ 2*‖x - y‖ := by
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (spot_le ω x y)

theorem bare_far {x y : Site} (hx : x ∈ bare ω r a κ P)
    (hy : spot ω y ∈ prior r a e) : κ/2*r ≤ ‖x - y‖ := by
  obtain ⟨h₁,_,h₂⟩ := prior_iff.mp hy
  have hi := im_le ω x y
  have h₃ := (Complex.abs_im_le_norm (spot ω y)).trans_lt h₁
  have h₄ := abs_sub_abs_le_abs_sub (spot ω x).im (spot ω y).im
  have h₅ := abs_sub_abs_le_abs_sub (spot ω y).im (spot ω x).im
  rw [abs_sub_comm (spot ω y).im] at h₅
  rcases (Finset.mem_filter.mp hx).2 with h|h
  · linarith only [h,h₂,h₅,hi]
  linarith only [h,h₃,h₄,hi]

theorem covered_near (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ ≤ 1/4) (hw' : w ≤ κ/4)
    (hp : ∀ x ∈ P, spot ω x ∈ Column w r) {x y : Site} (hy : y ∈ covered ω r a κ P)
    (h : ‖x - y‖ ≤ κ/8*r) (he : e*r ≤ |(spot ω x).re|) : spot ω x ∈ prior r a e := by
  obtain ⟨hy,h₁,h₂⟩ := Finset.mem_filter.mp hy
  have hs := (spot_le ω x y).trans (mul_le_mul_of_nonneg_left h zero_le_two)
  have hi := (Complex.abs_im_le_norm _).trans hs
  have hj := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_im] at hi
  rw [Complex.sub_re] at hj
  have h₃ := (hp y hy).1
  have h₄ := abs_sub_abs_le_abs_sub (spot ω x).im (spot ω y).im
  have h₅ := abs_sub_abs_le_abs_sub (spot ω y).im (spot ω x).im
  have h₆ := abs_sub_abs_le_abs_sub (spot ω x).re (spot ω y).re
  rw [abs_sub_comm (spot ω y).im] at h₅
  have hm := mul_le_mul_of_nonneg_right hw' hr.le
  have hk := mul_pos hκ hr
  refine prior_iff.mpr ⟨?_,he,by linarith only [h₁,h₅,hi,hk]⟩
  have hx : |(spot ω x).re| ≤ κ/2*r := by linarith only [h₃,h₆,hj,hm]
  have hy : |(spot ω x).im| ≤ (1-3/4*κ)*r := by linarith only [h₂,h₄,hi]
  refine (sq_lt_sq₀ (norm_nonneg _) hr.le).mp ?_
  rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq,← sq_abs (spot ω x).re,← sq_abs (spot ω x).im]
  have hz : 0 < r^2 := by positivity
  have u₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have u₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have u₃ : (κ/2)^2 + (1-3/4*κ)^2 < 1 := by nlinarith only [hκ,hκ']
  have u₄ := mul_lt_mul_of_pos_right u₃ hz
  linarith only [u₁,u₂,u₄]

theorem knot_near (hr : 0 < r) (hw : w ≤ κ) (hp : ∀ x ∈ P, spot ω x ∈ Column w r)
    (hP : Flat P) {k : Fin 4} {x y : Site} (hx : x ∈ knot ω r a κ P k) (hy : y ∈ knot ω r a κ P k) :
    ‖x - y‖ ≤ 4*κ*r := by
  obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp hy
  refine (le_spot ω ((hP x hx).trans (hP y hy).symm)).trans ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have h₃ := abs_sub (spot ω x).re (spot ω y).re
  have h₄ := abs_sub_le (spot ω x).im (crossing a k * r) (spot ω y).im
  rw [abs_sub_comm (crossing a k * r)] at h₄
  have := mul_le_mul_of_nonneg_right hw hr.le
  linarith only [h₁,h₂,h₃,h₄,(hp x hx).1,(hp y hy).1,this]

private theorem collect {T : Fin 4 → Finset Site}
    (hc : ∀ k, ∀ I, J ⊆ I → I ⊆ J ∪ Finset.univ.biUnion T → Layer.cmi ν I (T k) Q ≤ c) :
    Layer.cmi ν J (Finset.univ.biUnion T) Q ≤ 4*c := by
  have h (L : Finset (Fin 4)) : Layer.cmi ν J (L.biUnion T) Q ≤ L.card*c := by
    induction L using Finset.induction_on with
    | empty => simp [Layer.cmi]
    | @insert k L hk ih =>
      rw [Finset.biUnion_insert,Finset.union_comm,successive,Finset.card_insert_of_notMem hk,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add ih (hc k _ Finset.subset_union_left (Finset.union_subset_union
        (Finset.Subset.refl _) (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _))))
  exact (h Finset.univ).trans_eq (by norm_num)

theorem caps (hν : IsFreeBoundaryState betaChi ν) (ht : Thin ν) (hl : Slit ν) (hc : Corner ν) :
    Caps ν := by
  intro a s ε ha hu hs hε
  obtain ⟨m,hm⟩ := hc (ε/8) (by positivity)
  let κ := min (a/4) (min s (s/(5*((m:ℝ)+1))))
  have hκ : 0 < κ := by unfold κ; positivity
  have ka : κ ≤ a/4 := min_le_left ..
  have ks : κ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have km : κ*(5*((m:ℝ)+1)) ≤ s :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w₁,hw₁,h₁⟩ := ht (κ/2) (ε/8) (by positivity) (by positivity)
  obtain ⟨w₂,hw₂,h₂⟩ := hl (κ/8) (ε/8) (by positivity) (by positivity)
  refine ⟨min (κ/4) (min w₁ w₂),by positivity,?_⟩
  have hn : Tendsto (fun r : ℝ => ⌈4*κ*r⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [h₁,h₂,hn.eventually hm,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hκ).eventually_ge_atTop 1] with r g₁ g₂ g₃ hr hr'
  intro ω hω e he hew J P Q hJ hP hj hp hn hq
  set w := min (κ/4) (min w₁ w₂)
  have hw : 0 < w := by unfold w; positivity
  have hwκ : w ≤ κ/4 := min_le_left ..
  have hw₁' : w ≤ w₁ := (min_le_right ..).trans (min_le_left ..)
  have hw₂' : w ≤ w₂ := (min_le_right ..).trans (min_le_right ..)
  have column {v : ℝ} (hv : w ≤ v) {x : Site} (hx : x ∈ P) : spot ω x ∈ Column v r :=
    ⟨(hp x hx).1.trans (mul_le_mul_of_nonneg_right hv hr.le),(hp x hx).2⟩
  have hsr : 0 < s*r := by positivity
  have hkr : 0 < κ/2*r := by positivity
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hq x hx x hy
    rw [sub_self,norm_zero] at h
    exact hsr.not_ge h
  let B := bare ω r a κ P
  let C := covered ω r a κ P
  have hB : B ⊆ P := Finset.filter_subset _ _
  have hC : C ⊆ P := Finset.filter_subset _ _
  have hK (k) : knot ω r a κ P k ⊆ P := Finset.filter_subset _ _
  have hb : Layer.cmi ν J B Q ≤ ε/8 := by
    have hh : ∀ x ∈ B, ∀ y ∈ Q ∪ J, κ/2*r ≤ ‖x - y‖ := fun x hx y hy => by
      rcases Finset.mem_union.mp hy with hy|hy
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) (hq x (hB hx) y hy)
        linarith only [ks,hκ]
      exact bare_far hx (hj y hy)
    have h := release (A := ∅) (J := J) (P := B) hν (Finset.subset_union_left : Q ⊆ Q ∪ J)
      (by simp) (Finset.disjoint_left.mpr fun x hx hy => by
        have h := hh x hx x hy
        rw [sub_self,norm_zero] at h
        exact hkr.not_ge h)
    rw [Finset.inter_empty] at h
    exact h.trans (g₁ ω hω B (Q ∪ J) (fun x hx => hP x (hB hx)) (fun x hx => column hw₁' (hB hx)) hh)
  have hc' : Layer.cmi ν (J ∪ B) C Q ≤ ε/8 := by
    refine g₂ ω hω (J ∪ B) C Q ?_ (fun x hx => hP x (hC hx)) (fun x hx => column hw₂' (hC hx))
      (fun x h₀ y hy hxy => ?_) fun x hx y hy => ?_
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hJ x hx
      exact hP x (hB hx)
    · by_cases h : e*r ≤ |(spot ω x).re|
      · refine Or.inl (Finset.mem_union_left _ (hn x h₀ y (hC hy) (hxy.trans ?_)
          (covered_near hr hκ (by linarith only [ka,hu]) hwκ hp hy hxy h)))
        exact mul_le_mul_of_nonneg_right (by linarith only [ks,hκ]) hr.le
      refine Or.inr ⟨(not_le.mp h).le.trans (mul_le_mul_of_nonneg_right (hew.trans hw₂') hr.le),?_⟩
      have hi := im_le ω x y
      have h₄ := abs_sub_abs_le_abs_sub (spot ω x).im (spot ω y).im
      have h₅ := (Finset.mem_filter.mp hy).2.2
      have := mul_le_mul_of_nonneg_right (show κ/4 ≤ κ by linarith only [hκ]) hr.le
      linarith only [hi,h₄,h₅,hxy,this,hr]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hr.le) (hq x (hC hx) y hy)
    linarith only [ks,hκ]
  have hk (k) (I : Finset Site) (h₀ : J ∪ (B ∪ C) ⊆ I)
      (hi : I ⊆ J ∪ (B ∪ C) ∪ Finset.univ.biUnion (knot ω r a κ P)) :
      Layer.cmi ν I (knot ω r a κ P k) Q ≤ ε/8 := by
    rcases (knot ω r a κ P k).eq_empty_or_nonempty with h|⟨o,ho⟩
    · rw [h]
      simp only [Layer.cmi,Finset.union_empty]
      linarith only [hε]
    refine g₃ o I _ Q ?_ (fun x hx => mem_cube.mpr ?_) (Finset.disjoint_left.mpr fun y hy hz => ?_)
    · intro x hx
      rcases Finset.mem_union.mp (hi hx) with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · exact hJ x hx
        exact hP x ((Finset.union_subset hB hC) hx)
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      exact hP x (hK j hj)
    · exact (knot_near hr (hwκ.trans (by linarith only [hκ])) hp hP hx ho).trans (Nat.le_ceil _)
    have h₁ := hq o (hK k ho) y hy
    have h₂ := mem_cube.mp hz
    rw [norm_sub_rev] at h₂
    have h₃ := (Nat.ceil_lt_add_one (show 0 ≤ 4*κ*r by positivity)).le
    rw [Nat.cast_mul] at h₂
    have hr'' : 1 ≤ κ*r := hr'
    have h₄ : (m:ℝ)*⌈4*κ*r⌉₊ ≤ m*(5*κ*r) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃,hr'']) (Nat.cast_nonneg _)
    have h₅ := mul_le_mul_of_nonneg_right km hr.le
    have h₆ : 0 < κ*r := by positivity
    linarith only [h₁,h₂,h₄,h₅,h₆]
  have h₀ := widen (J := J) hν (parts ω r a κ P) (Finset.Subset.refl Q) (hd.mono_left
    (Finset.union_subset (Finset.union_subset hB hC) (Finset.biUnion_subset.mpr fun k _ => hK k)))
  have h₃ := collect (Q := Q) hk
  rw [successive,successive] at h₀
  exact (h₀.trans (add_le_add (add_le_add hb hc') h₃)).trans (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
