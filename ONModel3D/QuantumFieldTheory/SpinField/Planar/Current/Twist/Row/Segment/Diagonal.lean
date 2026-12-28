module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import Mathlib.Analysis.SpecificLimits.Basic

/-! Fixed shifts and a diagonal choice on the actual terminal
intervals. The diagonal uses all sufficiently large records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open Filter
open IntegerCharge.Growth.History (count sum_count)
open Region.Sparse (Rare)
open scoped Classical

variable {l : ℕ} {δ a : ℝ}

theorem span_top (ha : 0 < a) :
    Tendsto (fun s : ℕ => (⌊a * (Nat.log 2 s:ℝ)⌋₊ : ℝ)) atTop atTop := by
  have ht : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    exact (eventually_ge_atTop (2^k)).mono fun _ h => Nat.le_log_of_pow_le (by decide) h
  exact tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_mul_atTop a ha).comp ht)

private theorem shift_count {E F : Set ℕ} {d : ℕ} (hs : ∀ v ∈ E, v+d ∈ F)
    (m n : ℕ) (h : m ≤ n) :
    count E m n ≤ count F m n + d := by
  have ht : count E m n ≤ count F m (n+d) := by
    refine Finset.card_le_card_of_injOn (fun i => i+d) ?_ ?_
    · intro i hi
      obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
      obtain ⟨hm,hn⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (show m ≤ i+d ∧ i+d < n+d by omega),hs i hv⟩
    exact fun i _ j _ hij => Nat.add_right_cancel hij
  rw [← sum_count F h (Nat.le_add_right _ _)] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  exact (Finset.card_filter_le _ (· ∈ F)).trans_eq (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])

theorem shift_rare {E F : Set ℕ} {d : ℕ} (ha : 0 < a)
    (hs : ∀ v ∈ E, v+d ∈ F) (hf : Rare l δ a F) : Rare l δ a E := by
  intro ζ hζ
  have hg := (span_top ha).const_mul_atTop (half_pos hζ)
  filter_upwards [hf _ (half_pos hζ),hg.eventually_ge_atTop d] with s h₁ h₂ hr
  let n := Nat.log 2 s
  let N := ⌊a * (n:ℝ)⌋₊
  have hc : (count E (n-N) n:ℝ) ≤ count F (n-N) n + (d:ℝ) := by
    exact_mod_cast shift_count hs (n-N) n (Nat.sub_le ..)
  exact hc.trans ((add_le_add (h₁ hr) h₂).trans_eq (by ring))

theorem rare_subset {E F : Set ℕ} (h : Rare l δ a F) (he : E ⊆ F) : Rare l δ a E := by
  intro ζ hζ
  filter_upwards [h ζ hζ] with s hs hr
  exact (Nat.cast_le.mpr (IntegerCharge.Growth.History.count_mono he _ _)).trans (hs hr)

theorem rare_union {E F : Set ℕ} (h : Rare l δ a E) (h' : Rare l δ a F) :
    Rare l δ a (E ∪ F) := by
  intro ζ hζ
  filter_upwards [h _ (half_pos hζ),h' _ (half_pos hζ)] with s hs hs' hr
  refine (Nat.cast_le.mpr (IntegerCharge.Growth.History.count_union E F _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (hs hr) (hs' hr)).trans_eq (by ring)

private theorem count_local (E F : Set ℕ) {m n : ℕ} (h : ∀ i, i < n → i ∈ E → i ∈ F) :
    count E m n ≤ count F m n := by
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hi,hv⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,h _ (Finset.mem_Ico.mp hi).2 hv⟩

theorem diagonal {E : ℕ → Set ℕ} (hm : Monotone E) (he : ∀ m, Rare l δ a (E m)) :
    ∃ F : Set ℕ, Rare l δ a F ∧ ∀ m : ℕ, ∀ᶠ v in atTop, v ∈ E m → v ∈ F := by
  choose T hT using fun m => eventually_atTop.mp (he m (1/((m:ℝ)+1)) (by positivity))
  let F : Set ℕ := {v | ∃ m : ℕ, m ≤ v ∧ T m ≤ v ∧ v ∈ E m}
  refine ⟨F,?_,fun m => ?_⟩
  · intro ζ hζ
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hζ)
    filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (T M)] with s h₁ h₂ hr
    let W := (Finset.Iic s).filter fun k => T k ≤ s
    have h₀ : M ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr h₁,h₂⟩
    have hW : W.Nonempty := ⟨_,h₀⟩
    let t := W.max' hW
    have ht : T t ≤ s := (Finset.mem_filter.mp (W.max'_mem hW)).2
    let n := Nat.log 2 s
    let N := ⌊a * (n:ℝ)⌋₊
    have hc : count F (n-N) n ≤ count (E t) (n-N) n := by
      refine count_local _ _ ?_
      rintro v hv ⟨k,hk,hk',he⟩
      have hv' := hv.le.trans (Nat.log_le_self 2 s)
      have hkt : k ≤ t := Finset.le_max' W k (Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (hk.trans hv'),hk'.trans hv'⟩)
      exact hm hkt he
    exact (Nat.cast_le.mpr hc).trans ((hT t s ht hr).trans
      (mul_le_mul_of_nonneg_right (hM t (Finset.le_max' W M h₀)) (Nat.cast_nonneg _)))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (T m)] with v hv hv' hv''
  exact ⟨m,hv,hv',hv''⟩

theorem avoid (A : ℕ → Set ℕ) (hA : ∀ d, Rare l δ a (A d)) :
    ∃ P : ℕ → Prop, Rare l δ a {j | ¬ P j} ∧
      ∀ d, ∀ᶠ j in atTop, P j → j ∉ A d := by
  let E (m : ℕ) := {v | ∃ d ≤ m, v ∈ A d}
  have hm : Monotone E := by
    rintro i j h v ⟨d,hd,hv⟩
    exact ⟨d,hd.trans h,hv⟩
  have he (m : ℕ) : Rare l δ a (E m) := by
    induction m with
    | zero => simpa [E] using hA 0
    | succ m ih =>
      refine rare_subset (rare_union ih (hA (m+1))) ?_
      rintro v ⟨d,hd,hv⟩
      rcases hd.eq_or_lt with rfl|h
      · exact Or.inr hv
      exact Or.inl ⟨d,Nat.le_of_lt_succ h,hv⟩
  obtain ⟨F,hF,hf⟩ := diagonal hm he
  refine ⟨fun j => j ∉ F,by simpa using hF,fun d => ?_⟩
  filter_upwards [hf d] with j hj hj' ha
  exact hj' (hj ⟨d,le_rfl,ha⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
