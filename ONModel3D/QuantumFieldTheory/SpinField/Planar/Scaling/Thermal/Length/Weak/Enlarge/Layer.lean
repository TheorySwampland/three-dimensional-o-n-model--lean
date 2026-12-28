module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Shell

/-! Count the disjoint crossing bands on the part of a field path before its first ghost visit. No restriction is placed on its suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Enlarge

variable {I E α ι : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) {q : I → ℝ} {a b : I}

theorem count_hits (hq : 0 ≤ q) (T : Finset α) (S : Finset ι) (A : ι → I → Prop)
    (B : I → Prop)
    (h : ∀ w, ordinary G q a b w ≠ 0 → Height.First B (· ≠ b) w →
      ∃ f : α → ι, Set.InjOn f T ∧ ∀ v ∈ T, f v ∈ S ∧ Height.First (A (f v)) (· ≠ b) w) :
    (T.card : ℝ) * (reach G q a b B).toReal ≤ ∑ i ∈ S, (reach G q a b (A i)).toReal := by
  have ht : (T.card : ℝ≥0∞) * reach G q a b B ≤ ∑ i ∈ S, reach G q a b (A i) := by
    unfold reach tested
    rw [← ENNReal.tsum_mul_left, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun w => ?_
    by_cases hw : ordinary G q a b w = 0
    · rw [hw,mul_zero,mul_zero]
      exact zero_le
    by_cases hh : Height.First B (· ≠ b) w
    · obtain ⟨f,hf,hs⟩ := h w hw hh
      rw [priorMark,ite_eq_left hh,one_mul,← nsmul_eq_mul,← Finset.sum_const]
      refine Finset.sum_le_sum_of_injOn f hf ?_ (fun v hv => ?_) (fun _ _ _ => zero_le)
      · intro i hi
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
        exact (hs v hv).1
      · rw [priorMark,ite_eq_left (hs v hv).2,one_mul]
    rw [priorMark,ite_eq_right hh,zero_mul,mul_zero]
    exact zero_le
  have hv (i : ι) (_ : i ∈ S) : reach G q a b (A i) ≠ ⊤ := reach_finite G hq
  have he := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hv) ht
  rwa [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_sum hv] at he

variable {G} {p : I → Site} {S : Finset I} {h : ℝ} {hh : 0 ≤ h}
    {r : Option I → ℝ} {s t n k : ℕ}

theorem crossing (ha : p a ∉ box (2*s))
    (hs : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (ht : 1 ≤ t) (hk : k*(4*t) ≤ s) (w : List (Option I))
    (hw : ordinary (ghost G S hh) r (some a) none w ≠ 0)
    (hit : Height.First (target p 0 s) (· ≠ none) w) :
    ∃ f : Site → Site, Set.InjOn f (box t) ∧ ∀ v ∈ box t, f v ∈ Packing.shell t s k ∧
      Height.First (target p (f v) t) (· ≠ none) w := by
  obtain ⟨u,j,v,rfl,hj,_,hu⟩ := hit.split
  have hn : ∀ i ∈ u ++ [j], i ≠ none := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hu i h
    rw [List.mem_singleton.mp h]
    intro e
    rw [e] at hj
    exact hj
  rw [show u ++ j :: v = (u ++ [j]) ++ v by simp] at hw ⊢
  have hc := Choose.crosses ha hs hw hn ⟨j,by simp,hj⟩
  obtain ⟨y,hy,hy₁,hy₂⟩ := hc (s+k*(4*t)) (by omega) (by omega)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hk' : (k:ℝ)*(4*t) ≤ s := by exact_mod_cast hk
  push_cast at hy₁ hy₂
  refine ⟨fun x => p y - x, fun _ _ _ _ h => sub_right_inj.mp h,fun x hx => ⟨?_,?_⟩⟩
  · refine Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,?_,?_⟩
    · push_cast
      linarith only [hy₁,hk',norm_sub_le (p y) x,mem_box_norm.mp hx]
    · linarith only [hy₂,ht',norm_le_norm_sub_add (p y) x,mem_box_norm.mp hx]
    · linarith only [hy₁,ht',norm_sub_le (p y) x,mem_box_norm.mp hx]
  · have he : target p (p y-x) t (some y) := by
      change p y - (p y - x) ∈ box t
      rwa [sub_sub_cancel]
    exact (Height.first_suffix_iff ⟨_,hy,he⟩).mpr (Height.first_of_forall hy he hn)

theorem count (hq : 0 ≤ r) (ha : p a ∉ box (2*s))
    (hs : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (ht : 1 ≤ t) (hn : n*(4*t) ≤ s) :
    (n:ℝ) * (((box t).card:ℝ) * (reach (ghost G S hh) r (some a) none (target p 0 s)).toReal) ≤
      ∑ z ∈ box (2*s+t), (reach (ghost G S hh) r (some a) none (target p z t)).toReal := by
  let F (z : Site) := (reach (ghost G S hh) r (some a) none (target p z t)).toReal
  refine le_trans ?_ (Packing.shell_sum ht s n F (fun _ => ENNReal.toReal_nonneg))
  have hc (k : ℕ) (hk : k ∈ Finset.range n) :
      ((box t).card:ℝ) * (reach (ghost G S hh) r (some a) none (target p 0 s)).toReal ≤
        ∑ z ∈ Packing.shell t s k, F z :=
    count_hits (ghost G S hh) hq (box t) _ (fun z => target p z t) _ (crossing ha hs ht
      ((Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le).trans hn))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hc

end Enlarge
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
