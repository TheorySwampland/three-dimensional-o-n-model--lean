module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Precision

/-! Compare a relative path in a fixed cube to each of its translates.
A path avoiding the exact record must cross the plane at a missing site
or leave through one of the six faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph freeGraph_jump ordinary ordinary_last_step finish)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites misses through visits Side face boundary)
open Equator.Arm.Opening.Guard (missing)
open Equator.Arm.Opening.Guard.Hole (Open shift word_le misses_eq finish_mem)
open scoped ENNReal

variable {Λ J X : Finset Site} {o x : Site} {m r R : ℕ}

def kept (β : ℝ) [Detect.Coupling β] (o : Site) (R : ℕ) (a b : ↥Λ) (w : List ↥Λ) :=
  if ∀ j ∈ w, j.val-o ∈ box R then ordinary (freeGraph (Detect.coupling_pos β).le Λ) 1 a b w else 0

theorem union_bound (β : ℝ) [Detect.Coupling β] {a : ↥Λ} (ha : a.val-o ∈ box R) (b : ↥Λ) (w : List ↥Λ) :
    ordinary (freeGraph (Detect.coupling_pos β).le Λ) 1 a b w ≤
      kept β o R a b w +
      ∑ e : Side, visits (freeGraph (Detect.coupling_pos β).le Λ) (observedSites Λ (face o R e)) a b w := by
  by_cases hh : ∀ j ∈ w, j.val-o ∈ box R
  · rw [kept,ite_eq_left hh]
    exact le_self_add
  by_cases hw : ordinary (freeGraph (Detect.coupling_pos β).le Λ) 1 a b w = 0
  · rw [hw]
    exact zero_le
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨hj,hout⟩ := not_imp.mp hj
  have hf := NonGaussian.Height.first_of_forall (hit := fun z : ↥Λ => z.val-o ∉ box R)
    (good := fun _ => True) hj hout (by simp)
  obtain ⟨u,i,v,rfl,hi,hu,_⟩ := hf.split
  have hne : a ≠ i := by rintro rfl; exact hi ha
  obtain ⟨z,hz,hjump⟩ := ordinary_last_step hne hw
  obtain ⟨e,he⟩ := boundary (not_not.mp (hu z hz)) hi (freeGraph_jump _ _ hjump)
  refine (le_trans ?_ (Finset.single_le_sum (f := fun e : Side =>
    visits (freeGraph (Detect.coupling_pos β).le Λ) (observedSites Λ (face o R e)) a b (u ++ i :: v))
    (fun _ _ => zero_le) (Finset.mem_univ e))).trans le_add_self
  rw [visits,ite_eq_right (show ¬∀ j ∈ u ++ i :: v, j ∉ observedSites Λ (face o R e) from
    fun hn => hn i (by simp) ((mem_observedSites _ _ _).mpr he))]

open scoped Classical in
def inner (β : ℝ) [Detect.Coupling β] (J : Finset Site) (o : Site) (R : ℕ) (x : Site) (a b : ↥(box m)) : ℝ≥0∞ :=
  ∑' w : List ↥(box m), if Open J o R x w then
    ordinary (freeGraph (Detect.coupling_pos β).le (box m)) 1 a b w else 0

/-- Leaving the large cube is paid by one of its six faces. -/
theorem misses_le (β : ℝ) [Detect.Coupling β] (h : ∀ z ∈ box m, x + z ∈ Λ) (hR : ∀ z, z - o ∈ box R → z - x ∈ box m)
    (a b : ↥(box m)) (ha : x + a.val - o ∈ box R) :
    misses (freeGraph (Detect.coupling_pos β).le Λ) (observedSites Λ J) (shift h a) (shift h b) ≤
      inner β J o R x a b + ∑ e : Side, through (freeGraph (Detect.coupling_pos β).le Λ)
        (observedSites Λ (face o R e)) (shift h a) (shift h b) := by
  classical
  let g := freeGraph (Detect.coupling_pos β).le Λ
  let F := fun w : List ↥Λ => if ∀ i ∈ w, i ∉ observedSites Λ J then
    kept β o R (shift h a) (shift h b) w else 0
  have hs : Function.support F ⊆ Set.range (List.map (shift h)) := by
    intro w hw
    rw [Set.range_list_map]
    intro i hi
    have hk : ∀ j ∈ w, j.val - o ∈ box R := by
      by_contra hn
      refine hw ?_
      simp only [F,kept,ite_eq_right hn,ite_self]
    exact ⟨⟨i.val - x,hR _ (hk i hi)⟩,Subtype.ext (add_sub_cancel _ _)⟩
  have hF : (∑' w, F w) ≤ inner β J o R x a b := by
    rw [← (List.map_injective_iff.mpr (shift h).injective).tsum_eq hs,inner]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : Open J o R x w
    · rw [ite_eq_left hw]
      refine le_trans ?_ (word_le (Detect.coupling_pos β).le h a b w)
      simp only [F,kept]
      split
      · split
        · exact le_rfl
        exact zero_le
      exact zero_le
    refine le_of_eq_of_le ?_ zero_le
    obtain ⟨i,hi⟩ := not_forall.mp hw
    obtain ⟨hi,hn⟩ := Classical.not_imp.mp hi
    simp only [F,kept]
    split
    · rename_i h₁
      split
      · rename_i h₂
        exact (hn ⟨fun hj => h₁ _ (List.mem_map_of_mem hi) ((mem_observedSites ..).mpr hj),
          h₂ _ (List.mem_map_of_mem hi)⟩).elim
      rfl
    rfl
  rw [misses_eq]
  refine le_trans (tsum_le_tsum (g := fun w => F w +
    ∑ e : Side, visits g (observedSites Λ (face o R e)) (shift h a) (shift h b) w) fun w => ?_) ?_
  · by_cases hw : ∀ i ∈ w, i ∉ observedSites Λ J
    · simp only [F,ite_eq_left hw]
      exact union_bound β ha _ w
    rw [ite_eq_right hw]
    exact zero_le
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact add_le_add hF le_rfl

variable {β : ℝ} [Detect.Coupling β]

/-- A walk from above a level to the level or below visits it. -/
theorem crossing {a b : ↥Λ} {w : List ↥Λ} {h : ℤ}
    (hw : ordinary (freeGraph (Detect.coupling_pos β).le Λ) 1 a b w ≠ 0)
    (ha : h < a.val 0) (hb : b.val 0 ≤ h) : ∃ i ∈ w, i.val 0 = h := by
  have hm : b ∈ w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons i w =>
      have he : i = a ∧ finish i w = b := by
        by_contra hn
        exact hw (ite_eq_right hn)
      exact he.2 ▸ finish_mem i w
  obtain ⟨u,j,v,rfl,hj,hu,_⟩ := (NonGaussian.Height.first_of_forall
    (hit := fun z : ↥Λ => z.val 0 ≤ h) (good := fun _ => True) hm hb (by simp)).split
  have hne : a ≠ j := by
    rintro rfl
    exact ha.not_ge hj
  obtain ⟨i,hi,hjump⟩ := ordinary_last_step hne hw
  have hi' := not_le.mp (hu i hi)
  refine ⟨j,by simp,le_antisymm hj ?_⟩
  obtain ⟨k,he|he⟩ := freeGraph_jump _ _ hjump
  all_goals
    have hh := congrFun he 0
    simp only [Pi.add_apply,Pi.single_apply] at hh
    split at hh <;> omega

open scoped Classical in
theorem starts (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) {b : ↥(box m)} (h0 : (0:Site) ∈ box m)
    (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0) {w : List ↥(box m)}
    (hw : ordinary (freeGraph (Detect.coupling_pos β).le (box m)) 1 ⟨0,h0⟩ b w ≠ 0) :
    (X.filter fun x => Open J o R x w).card ≤ r * (missing J o R).card := by
  let pick := fun h : ℤ => if hh : ∃ i ∈ w, i.val 0 = -h then hh.choose.val else 0
  have hp (x) (hx : x ∈ X) : ∃ i ∈ w, i.val 0 = -(x 0) ∧ pick (x 0) = i.val := by
    have hh : ∃ i ∈ w, i.val 0 = -(x 0) := by
      refine crossing hw ?_ ?_
      · change -(x 0) < 0
        have := (hX x hx).1
        omega
      have := hb x hx
      omega
    exact ⟨hh.choose,hh.choose_spec.1,hh.choose_spec.2,dite_eq_left hh⟩
  have hc : ((Icc (1:ℤ) r) ×ˢ missing J o R).card = r * (missing J o R).card := by
    rw [card_product,Int.card_Icc]
    congr 1
    omega
  rw [← hc]
  refine card_le_card_of_injOn (fun x => (x 0,x + pick (x 0))) ?_ ?_
  · intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    obtain ⟨i,hi,he,hq⟩ := hp x hx
    obtain ⟨h₁,h₂⟩ := ho i hi
    refine mem_product.mpr ⟨mem_Icc.mpr (hX x hx),?_⟩
    change x + pick (x 0) ∈ missing J o R
    rw [hq]
    refine mem_filter.mpr ⟨?_,?_,h₁⟩
    · simpa only [add_sub_cancel] using (mem_move (Λ := box R) o (x + i.val - o)).mpr h₂
    rw [Pi.add_apply,he,add_neg_cancel]
  intro x _ y _ he
  have h₁ : x 0 = y 0 := congrArg Prod.fst he
  have h₂ : x + pick (x 0) = y + pick (y 0) := congrArg Prod.snd he
  rw [h₁] at h₂
  exact add_right_cancel h₂

/-- The total inner mass over all starts, for one displacement. -/
theorem inner_sum {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : Detect.Row β μ)
    (hX : ∀ x ∈ X, 1 ≤ x 0 ∧ x 0 ≤ r) (b : ↥(box m)) (h0 : (0:Site) ∈ box m)
    (hb : ∀ x ∈ X, x 0 + b.val 0 ≤ 0) :
    (∑ x ∈ X, inner β J o R x ⟨0,h0⟩ b) ≤
      ENNReal.ofReal ((r * (missing J o R).card : ℕ) * twoPoint μ b.val) := by
  classical
  unfold inner
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hl := hμ.response_le_twoPoint le_rfl (⟨0,h0⟩ : ↥(box m)) b
  rw [show b.val - (⟨0,h0⟩ : ↥(box m)).val = b.val from sub_zero _] at hl
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hl) _)
  rw [← NonGaussian.Bridge.ordinary_total _ zero_le_one,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases hw : ordinary (freeGraph (Detect.coupling_pos β).le (box m)) 1 ⟨0,h0⟩ b w = 0
  · simp only [hw,mul_zero,le_refl]
  exact mul_le_mul_left (Nat.cast_le.mpr (starts hX h0 hb hw)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole
end
