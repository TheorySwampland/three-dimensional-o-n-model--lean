module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free.Induced
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Face
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Word

/-! # Moving one relative word through a finite free box

A walk that stays near its start is read as a relative word in a fixed
box. Its mass in any larger graph is at most its mass in that box, for
every position of the start. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites misses through visits kept
  Side face union_bound ordinary_mono)
open NonGaussian.Bridge.Trial (passed)
open Current.Twist.Row.Aperture.Free (Induced Extension extend)
open XY.Current (internalBonds mem_internal)
open scoped ENNReal

variable {Λ J : Finset Site} {o x : Site} {m R : ℕ} {β : ℝ}

/-- The box of radius m, moved to the start x. -/
def shift (h : ∀ z ∈ box m, x + z ∈ Λ) : ↥(box m) ↪ ↥Λ :=
  ⟨fun z => ⟨x + z.val,h _ z.property⟩,
    fun _ _ e => Subtype.ext (add_left_cancel (congrArg Subtype.val e))⟩

theorem target_add (x : Site) (e : LatticeBond) :
    target (x + e.1,e.2) = x + target e := add_assoc _ _ _

def bond (h : ∀ z ∈ box m, x + z ∈ Λ) : ↥(internalBonds (box m)) ↪ ↥(internalBonds Λ) :=
  ⟨fun e => ⟨(x + e.val.1,e.val.2),mem_internal.mpr ⟨h _ (mem_internal.mp e.property).1,
    (target_add x e.val).symm ▸ h _ (mem_internal.mp e.property).2⟩⟩,
    fun _ _ e => Subtype.ext (Prod.ext
      (add_left_cancel (congrArg (fun z => z.val.1) e)) (congrArg (fun z => z.val.2) e))⟩

theorem moved (hb : 0 ≤ β) (h : ∀ z ∈ box m, x + z ∈ Λ) :
    Induced (freeGraph hb (box m)) (freeGraph hb Λ) (shift h) (bond h) := by
  refine ⟨fun _ => rfl,fun e => Subtype.ext (target_add x e.val),fun _ => rfl,?_⟩
  rintro d ⟨u,hu⟩ ⟨v,hv⟩
  have h₁ : x + u.val = d.val.1 := congrArg Subtype.val hu
  have h₂ : x + v.val = target d.val := congrArg Subtype.val hv
  have h₃ : target (d.val.1 - x,d.val.2) = v.val := by
    refine add_left_cancel (a := x) ?_
    rw [← target_add,add_sub_cancel,h₂]
  have he : (d.val.1 - x,d.val.2) ∈ internalBonds (box m) := by
    refine mem_internal.mpr ⟨?_,h₃.symm ▸ v.property⟩
    change d.val.1 - x ∈ box m
    rw [← h₁,add_sub_cancel_left]
    exact u.property
  exact ⟨⟨_,he⟩,Subtype.ext (Prod.ext (add_sub_cancel _ _) rfl)⟩

theorem word_le (hb : 0 ≤ β) (h : ∀ z ∈ box m, x + z ∈ Λ) (a b : ↥(box m))
    (w : List ↥(box m)) :
    ordinary (freeGraph hb Λ) 1 (shift h a) (shift h b) (w.map (shift h)) ≤
      ordinary (freeGraph hb (box m)) 1 a b w := by
  have he := extend (shift h) (1 : ↥(box m) → ℝ)
  obtain ⟨h₀,h₁⟩ := he.bounds zero_le_one le_rfl
  rw [(moved hb h).ordinary_map he]
  refine ordinary_mono _ h₀ h₁ fun i hi => ?_
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact he.value j

theorem misses_eq {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : NonGaussian.Bridge.Graph I E)
    (S : Finset I) (a b : I) :
    misses g S a b = ∑' w, if ∀ i ∈ w, i ∉ S then ordinary g 1 a b w else 0 := by
  rw [← ENNReal.add_right_inj (NonGaussian.Bridge.Prediction.finite g S a b).1,
    NonGaussian.Bridge.Prediction.through_add,
    ← NonGaussian.Bridge.ordinary_total g zero_le_one,through,← tsum_add]
  refine tsum_congr fun w => ?_
  by_cases h : ∀ i ∈ w, i ∉ S
  · rw [visits,ite_eq_left h,ite_eq_left h,zero_add]
  rw [visits,ite_eq_right h,ite_eq_right h,add_zero]

/-- The relative words that start at x, stay in the large cube, and
avoid the record. -/
def Open (J : Finset Site) (o : Site) (R : ℕ) (x : Site) (w : List ↥(box m)) : Prop :=
  ∀ i ∈ w, x + i.val ∉ J ∧ x + i.val - o ∈ box R

open scoped Classical in
def inner (J : Finset Site) (o : Site) (R : ℕ) (x : Site) (a b : ↥(box m)) : ℝ≥0∞ :=
  ∑' w : List ↥(box m), if Open J o R x w then
    ordinary (freeGraph betaChi_pos.le (box m)) 1 a b w else 0

/-- Leaving the large cube is paid by one of its six faces. -/
theorem misses_le (h : ∀ z ∈ box m, x + z ∈ Λ) (hR : ∀ z, z - o ∈ box R → z - x ∈ box m)
    (a b : ↥(box m)) (ha : x + a.val - o ∈ box R) :
    misses (freeGraph betaChi_pos.le Λ) (observedSites Λ J) (shift h a) (shift h b) ≤
      inner J o R x a b + ∑ e : Side, through (freeGraph betaChi_pos.le Λ)
        (observedSites Λ (face o R e)) (shift h a) (shift h b) := by
  classical
  let g := freeGraph betaChi_pos.le Λ
  let F := fun w : List ↥Λ => if ∀ i ∈ w, i ∉ observedSites Λ J then
    kept o R (shift h a) (shift h b) w else 0
  have hs : Function.support F ⊆ Set.range (List.map (shift h)) := by
    intro w hw
    rw [Set.range_list_map]
    intro i hi
    have hk : ∀ j ∈ w, j.val - o ∈ box R := by
      by_contra hn
      refine hw ?_
      simp only [F,kept,ite_eq_right hn,ite_self]
    exact ⟨⟨i.val - x,hR _ (hk i hi)⟩,Subtype.ext (add_sub_cancel _ _)⟩
  have hF : (∑' w, F w) ≤ inner J o R x a b := by
    rw [← (List.map_injective_iff.mpr (shift h).injective).tsum_eq hs,inner]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : Open J o R x w
    · rw [ite_eq_left hw]
      refine le_trans ?_ (word_le betaChi_pos.le h a b w)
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
      exact union_bound ha _ w
    rw [ite_eq_right hw]
    exact zero_le
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact add_le_add hF le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Hole
end
