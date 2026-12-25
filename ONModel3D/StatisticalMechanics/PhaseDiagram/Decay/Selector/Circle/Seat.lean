module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Option

/-! Pairing sums with one label at some sites and a second one at others: the expansions which
correspond to the contraction of an ordinary label and to the two extra labels of
nullcone/diagram.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_step pairSum_empty
  pairSum_nonneg erase_pair_ssubset)

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {W : ι → ι → ℝ} {V : κ → κ → ℝ}
  {s D : Finset ι} {k l v w : ι}

/-- Pairing sums do not depend on the names of the elements. -/
theorem pairSum_image (hW : ∀ a b, W a b = W b a) (hV : ∀ a b, V a b = V b a) {φ : κ → ι}
    (t : Finset κ) (hφ : Set.InjOn φ t) (h : ∀ a ∈ t, ∀ b ∈ t, W (φ a) (φ b) = V a b) :
    pairSum W (t.image φ) = pairSum V t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [image_empty, pairSum_empty, pairSum_empty]
    have he {t' : Finset κ} (ht : t' ⊆ t) {b : κ} (hb : b ∈ t) :
        (t'.image φ).erase (φ b) = (t'.erase b).image φ := by
      ext c
      simp only [mem_erase, mem_image]
      constructor
      · rintro ⟨h1, d, hd, rfl⟩
        exact ⟨d, ⟨fun h' => h1 (h' ▸ rfl), hd⟩, rfl⟩
      · rintro ⟨d, ⟨h1, hd⟩, rfl⟩
        exact ⟨fun h' => h1 (hφ (mem_coe.mpr (ht hd)) (mem_coe.mpr hb) h'), d, hd, rfl⟩
    rw [pairSum_expand hW _ (mem_image_of_mem φ ha), pairSum_expand hV _ ha, he subset_rfl ha,
      sum_image fun b hb c hc => hφ (mem_coe.mpr (mem_of_mem_erase hb))
        (mem_coe.mpr (mem_of_mem_erase hc))]
    refine sum_congr rfl fun b hb => ?_
    have hbt := mem_of_mem_erase hb
    have hs : (t.erase a).erase b ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
    rw [h a ha b hbt, he (erase_subset _ _) hbt, ih _ (erase_pair_ssubset ha b)
      (hφ.mono (coe_subset.mpr hs)) fun c hc d hd => h c (hs hc) d (hs hd)]

variable [Fintype ι]

/-- The pairing sum of one label at the sites `s` and a second one at the sites `D`. -/
def seatSum (W : ι → ι → ℝ) (s D : Finset ι) : ℝ :=
  pairSum (fun p q : ι ×ₗ Bool => W (ofLex p).1 (ofLex q).1) (seats s D)

theorem seatSum_nonneg (h0 : ∀ a b, 0 ≤ W a b) (s D : Finset ι) : 0 ≤ seatSum W s D :=
  pairSum_nonneg (fun _ _ => h0 _ _) _

theorem mem_seats {p : ι ×ₗ Bool} :
    p ∈ seats s D ↔ (ofLex p).1 ∈ if (ofLex p).2 then D else s := by simp [seats]

theorem seatSum_single (hW : ∀ a b, W a b = W b a) (s : Finset ι) :
    seatSum W s ∅ = pairSum W s := by
  have h1 : seats s ∅ = s.image fun k => (toLex (k, false) : ι ×ₗ Bool) := by
    ext p
    obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective p
    cases b <;> simp [mem_seats]
  rw [seatSum, h1]
  exact pairSum_image (fun _ _ => hW _ _) hW s (fun a _ b _ h => by simpa using h) fun a _ b _ => rfl

theorem sum_seats (g : ι ×ₗ Bool → ℝ) (s D : Finset ι) :
    ∑ p ∈ seats s D, g p = ∑ k ∈ s, g (toLex (k, false)) + ∑ k ∈ D, g (toLex (k, true)) := by
  have h1 : ∑ p ∈ seats s D, g p =
      ∑ p : ι × Bool, if p.1 ∈ (if p.2 then D else s) then g (toLex p) else 0 := by
    rw [seats, sum_filter]
    exact Fintype.sum_equiv ofLex _ _ fun p => rfl
  rw [h1, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, add_comm]

theorem erase_seat (s D : Finset ι) (k : ι) :
    (seats s D).erase (toLex (k, false)) = seats (s.erase k) D ∧
      (seats s D).erase (toLex (k, true)) = seats s (D.erase k) := by
  constructor <;>
  · ext p
    obtain ⟨⟨l, b⟩, rfl⟩ := toLex.surjective p
    cases b <;> simp [mem_seats]

theorem seatSum_erase (hW : ∀ a b, W a b = W b a) (hl : l ∈ s) (hD : l ∈ D) :
    seatSum W (s.erase l) D = seatSum W s (D.erase l) := by
  let φ (p : ι ×ₗ Bool) : ι ×ₗ Bool :=
    if (ofLex p).1 = l then toLex (l, !(ofLex p).2) else p
  have hφ (p : ι ×ₗ Bool) : φ (φ p) = p := by
    obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective p
    by_cases hk : k = l
    · subst hk
      simp [φ]
    · simp [φ, hk]
  have hφ1 (p : ι ×ₗ Bool) : (ofLex (φ p)).1 = (ofLex p).1 := by
    by_cases hk : (ofLex p).1 = l
    · simp [φ, hk]
    · simp [φ, hk]
  have hφ2 (k : ι) (b : Bool) : φ (toLex (k, b)) = toLex (k, if k = l then !b else b) := by
    by_cases hk : k = l
    · subst hk
      simp [φ]
    · simp [φ, hk]
  have hi : seats (s.erase l) D = (seats s (D.erase l)).image φ := by
    ext p
    rw [mem_image]
    constructor
    · intro hp
      refine ⟨φ p, ?_, hφ p⟩
      obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective p
      rw [hφ2]
      by_cases hk : k = l
      · subst hk
        cases b <;> simp_all [mem_seats]
      · cases b <;> simp_all [mem_seats]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective q
      rw [hφ2]
      by_cases hk : k = l
      · subst hk
        cases b <;> simp_all [mem_seats]
      · cases b <;> simp_all [mem_seats]
  rw [seatSum, hi]
  exact pairSum_image (fun _ _ => hW _ _) (fun _ _ => hW _ _) _
    (fun p _ q _ h => by rw [← hφ p, h, hφ]) fun p _ q _ => by rw [hφ1, hφ1]

/-- The contraction of the ordinary label `k`. -/
theorem seatSum_pull (hW : ∀ a b, W a b = W b a) (hD : D ⊆ s) (hk : k ∈ s \ D) :
    seatSum W s D = ∑ l ∈ (s \ D).erase k, W k l * seatSum W ((s.erase k).erase l) D +
      2 * ∑ l ∈ D, W k l * seatSum W (s.erase k) (D.erase l) := by
  obtain ⟨hks, hkD⟩ := mem_sdiff.mp hk
  have h1 : (toLex (k, false) : ι ×ₗ Bool) ∈ seats s D := by simpa [mem_seats] using hks
  rw [seatSum, pairSum_expand (fun _ _ => hW _ _) _ h1, (erase_seat s D k).1, sum_seats]
  simp only [(erase_seat _ _ _).1, (erase_seat _ _ _).2, ofLex_toLex]
  have h2 : s.erase k = (s \ D).erase k ∪ D := by
    ext l
    simp only [mem_erase, mem_union, mem_sdiff]
    constructor
    · intro h
      by_cases hl : l ∈ D
      · exact .inr hl
      · exact .inl ⟨h.1, h.2, hl⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨fun h' => hkD (h' ▸ h), hD h⟩
  have h3 : Disjoint ((s \ D).erase k) D := (disjoint_sdiff_self_left).mono_left (erase_subset _ _)
  have h4 (g : ι → ℝ) : ∑ l ∈ s.erase k, g l = ∑ l ∈ (s \ D).erase k, g l + ∑ l ∈ D, g l := by
    rw [h2, sum_union h3]
  rw [h4, add_assoc, two_mul]
  refine congrArg _ (congrArg₂ (· + ·) (sum_congr rfl fun l hl => ?_) rfl)
  have hlk : l ∈ s.erase k := mem_erase.mpr ⟨fun h' => hkD (h' ▸ hl), hD hl⟩
  exact congrArg _ (seatSum_erase hW hlk hl)

/-- The two extra labels. -/
theorem seatSum_pair (hW : ∀ a b, W a b = W b a) (s : Finset ι) (hvw : v ≠ w) :
    seatSum W s {v, w} = W v w * pairSum W s +
      ∑ k ∈ s, ∑ l ∈ s.erase k, W v k * (W w l * pairSum W ((s.erase k).erase l)) := by
  have h1 (s : Finset ι) : seatSum W s {w} = ∑ l ∈ s, W w l * pairSum W (s.erase l) := by
    have h2 : (toLex (w, true) : ι ×ₗ Bool) ∈ seats s {w} := by simp [mem_seats]
    rw [seatSum, pairSum_expand (fun _ _ => hW _ _) _ h2, (erase_seat _ _ _).2, sum_seats,
      show ({w} : Finset ι).erase w = ∅ by simp, sum_empty, add_zero]
    refine sum_congr rfl fun l _ => ?_
    rw [(erase_seat _ _ _).1]
    exact congrArg _ (seatSum_single hW _)
  have h2 : (toLex (v, true) : ι ×ₗ Bool) ∈ seats s {v, w} := by simp [mem_seats]
  have h3 : ({v, w} : Finset ι).erase v = {w} := by
    rw [erase_insert]
    simpa using hvw
  rw [seatSum, pairSum_expand (fun _ _ => hW _ _) _ h2, (erase_seat _ _ _).2, sum_seats, h3,
    sum_singleton, (erase_seat _ _ _).2, show ({w} : Finset ι).erase w = ∅ by simp, add_comm]
  refine congrArg₂ (· + ·) (congrArg _ (seatSum_single hW _)) (sum_congr rfl fun k _ => ?_)
  rw [(erase_seat _ _ _).1, ← mul_sum]
  exact congrArg _ (h1 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
