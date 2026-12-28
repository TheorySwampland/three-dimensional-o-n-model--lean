module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Sweep

/-! A genuine field path that enters the inner cube pays a fixed
amount at every separated layer. All centers in the count have already
been approached before the field vertex is reached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Height.Crossing
open scoped Classical

namespace Choose

variable {I E : Type} (p : I → Site) (s : ℕ) (w : List (Option I))

def Crosses : Prop :=
  ∀ d : ℕ, s ≤ d → d ≤ 2*s →
    ∃ i : I, some i ∈ w ∧ ‖p i‖ ≤ d ∧ (d:ℝ)-1 < ‖p i‖

variable {p s w} {t k n L : ℕ}

theorem crosses [Fintype I] [Fintype E] [DecidableEq I] {G : Bridge.Graph I E}
    {S : Finset I} {a : I} {h : ℝ} {hh : 0 ≤ h} {q : Option I → ℝ}
    {v : List (Option I)}
    (ha : p a ∉ box (2*s))
    (hs : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hw : ordinary (ghost G S hh) q (some a) none (w ++ v) ≠ 0)
    (hn : ∀ i ∈ w, i ≠ none) (hit : ∃ y ∈ w, target p 0 s y) : Crosses p s w := by
  intro d hd hu
  obtain ⟨i,hi,hi'⟩ := hit
  have h' : target p 0 d i := by
    cases i with
    | none => exact (hn _ hi rfl).elim
    | some i => exact Cut.box_subset hd hi'
  obtain ⟨l,j,u,rfl,hj,hl,_⟩ :=
    (Height.first_of_forall hi h' (good := fun _ => True) (by simp)).split
  rw [List.append_assoc,List.cons_append] at hw
  have hne : some a ≠ j := by
    rintro rfl
    change p a - 0 ∈ box d at hj
    rw [sub_zero] at hj
    exact ha (Cut.box_subset hu hj)
  obtain ⟨x,hx,hjump⟩ := ordinary_last_step hne hw
  cases j with
  | none => exact (hn _ (by simp) rfl).elim
  | some j =>
    cases x with
    | none => exact (hn _ (List.mem_append.mpr (.inl hx)) rfl).elim
    | some i =>
      have hi' : p i-0 ∉ box d := hl (some i) hx
      change p j - 0 ∈ box d at hj
      rw [sub_zero] at hi' hj
      rw [ghost_jump] at hjump
      have he := norm_le_norm_sub_add (p i) (p j)
      rw [hs _ _ hjump (Cut.box_subset hu hj)] at he
      refine ⟨j,by simp,mem_box_norm.mp hj,?_⟩
      linarith only [he,lt_of_not_ge (mt mem_box_norm.mpr hi')]

def limit (s t n : ℕ) : ℝ :=
  n * (((box t).card:ℝ) * ((s:ℝ)/4)^4)

private def sectionAt (p : I → Site) (s t L k : ℕ) (w : List (Option I)) : Finset Site :=
  band (fun z => ‖z‖ + 2*t - s) (k*(4*(t:ℝ))) (4*t) (touch p s w (L*t))

private theorem Crosses.section_le (h : Crosses p s w) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hs : 4*t ≤ s) (hk : k*(8*t) ≤ s) :
    ((box t).card:ℝ) * ((s:ℝ)/4)^4 ≤
      ∑ z ∈ sectionAt p s t L k w, weight s z := by
  have hd : k*(4*t) ≤ s := (Nat.mul_le_mul_left k (show 4*t ≤ 8*t by omega)).trans hk
  obtain ⟨i,hi,hu,hv⟩ := h (s+k*(4*t)) (by omega) (by omega)
  have h₀ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : 4*(t:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (k:ℝ)*(8*t) ≤ s := by exact_mod_cast hk
  push_cast at hu hv
  have h₃ (v : Site) (h : v ∈ box t) : ‖p i-v‖ ≤ 2*(s:ℝ)-s/4 := by
    linarith only [hu,h₁,h₂,norm_sub_le (p i) v,mem_box_norm.mp h]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum_of_injOn (fun v => p i-v)
    (fun _ _ _ _ he => sub_right_inj.mp he) ?_ (fun v h => ?_) (fun _ _ _ => weight_nonneg _ _)
  · intro z hz
    obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,some i,hi,?_⟩,?_,?_⟩
    · push_cast
      linarith only [h₃ v h,h₁,h₀]
    · change p i-(p i-v) ∈ box (L*t)
      rw [sub_sub_cancel]
      exact Cut.box_subset (Nat.le_mul_of_pos_left _ hl) h
    · linarith only [hv,h₀,norm_le_norm_sub_add (p i) v,mem_box_norm.mp h]
    · linarith only [hu,h₀,norm_sub_le (p i) v,mem_box_norm.mp h]
  · apply pow_le_pow_left₀ (show 0 ≤ (s:ℝ)/4 by positivity)
    exact le_max_of_le_left (by linarith only [h₃ v h])

theorem Crosses.lower (h : Crosses p s w) (ht : 1 ≤ t) (hl : 1 ≤ L)
    (hs : 4*t ≤ s) (hn : n*(8*t) ≤ s) :
    limit s t n ≤ cost p s w (L*t) := by
  have he (k : ℕ) (hk : k ∈ Finset.range n) := h.section_le ht hl hs
    ((Nat.mul_le_mul_right (8*t) (Finset.mem_range.mp hk).le).trans hn)
  have hu := Finset.sum_le_sum he
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hu
  refine hu.trans ?_
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => weight_nonneg _ _)
    intro z hz
    obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hm).1
  · intro i _ j _ hij
    have h₀ : 0 < 4*(t:ℝ) := by positivity
    rcases lt_or_gt_of_ne hij with he|he
    · exact bands_disjoint _ _ h₀ he
    · exact (bands_disjoint _ _ h₀ he).symm

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
