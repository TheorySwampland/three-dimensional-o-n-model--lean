module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Tuple
public import Mathlib.Tactic.NormNum

/-! The double mark in the presence of a table, replica/reserve.md, section
每个点先冻结一枚. One label is frozen at each of one hundred sites. If most pairs of double
labels are independent, then the second label at the same site cannot lose one half of its
mass at all sites of a set, whatever table with at most four labels is added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Finset
open Duration (Window unit unit_nonneg)
open Threshold (BoundaryState)
open Decay.Graph.State (mass two)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {P : Multiset Window} {S : Finset Site} {n : ℕ} {e : ℝ}

/-- The mass of one double label. -/
def pole (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (y : Site) : ℝ :=
  mass i j ν W {unit y, unit y}

theorem real_step {x l z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 101 / 100) (hl : l ≤ 1 / 2)
    (h : (x - l) ^ 2 ≤ 4 * (x ^ 2 - z)) : z ≤ 24 / 25 := by
  rcases le_or_gt (1 / 2) x with h1 | h1
  · have h2 : (x - 1 / 2) ^ 2 ≤ (x - l) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · nlinarith [sq_nonneg (x - l)]

/-- The other labels of a choice. -/
def others (Y : Fin n → Site) (a : Fin n) : Multiset Window :=
  (univ.erase a).val.map fun b => unit (Y b)

theorem chosen_split (Y : Fin n → Site) (a : Fin n) : chosen Y = others Y a + {unit (Y a)} := by
  rw [chosen, others, add_comm, Multiset.singleton_add, ← Multiset.map_cons (fun b => unit (Y b)),
    erase_val, Multiset.cons_erase (mem_univ a)]

theorem others_nonneg (Y : Fin n → Site) (a : Fin n) : ∀ g ∈ others Y a, 0 ≤ g := fun g hg => by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hg
  exact unit_nonneg _

/-- The weighted sum of the chosen labels. -/
def blend (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window)
    (Y : Fin n → Site) : Window := ∑ a, ((n : ℝ) * pole i j ν W (Y a))⁻¹ • unit (Y a)

theorem mass_blend (Q : Multiset Window) (Y : Fin n → Site) :
    mass i j ν W (blend i j ν W Y ::ₘ Q) =
      ∑ a, ((n : ℝ) * pole i j ν W (Y a))⁻¹ * mass i j ν W (unit (Y a) ::ₘ Q) := by
  rw [← massMap_apply, blend, map_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, massMap_apply]

theorem mass_blend_blend (Q : Multiset Window) (Y : Fin n → Site) :
    mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ Q) =
      ∑ a, ∑ b, ((n : ℝ) * pole i j ν W (Y a))⁻¹ * (((n : ℝ) * pole i j ν W (Y b))⁻¹ *
        mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ Q)) := by
  rw [mass_blend]
  refine sum_congr rfl fun a _ => ?_
  rw [Multiset.cons_swap, mass_blend, mul_sum]
  exact sum_congr rfl fun b _ => by rw [Multiset.cons_swap]

section Tuple

variable (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hP : ∀ g ∈ P, 0 ≤ g)
  (hk : P.card ≤ 4) (hn : 0 < n) {Y : Fin n → Site} (hq : ∀ a, 0 < pole i j ν W (Y a))
  (hv : ∀ a, 100 / 101 ≤ two i j ν (unit (Y a)) W)
include h hij hW hn hq hv

omit h hij hW hn hv in
theorem blend_nonneg : 0 ≤ blend i j ν W Y := sum_nonneg fun a _ =>
  smul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hq a).le)) (unit_nonneg _)

/-- One more weighted label. -/
theorem blend_le : mass i j ν W (blend i j ν W Y ::ₘ chosen Y) ≤ 101 / 100 * mass i j ν W (chosen Y) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm := mass_nonneg h hij hW (chosen_nonneg Y)
  have key (a : Fin n) : mass i j ν W (unit (Y a) ::ₘ chosen Y) ≤
      101 / 100 * pole i j ν W (Y a) * mass i j ν W (chosen Y) := by
    rcases hm.eq_or_lt with h0 | h0
    · have := mass_cons_le h hij hW (unit_nonneg (Y a)) (chosen_nonneg Y)
      rw [← h0, mul_zero] at this ⊢
      exact this
    have hs := chosen_split Y a
    have hone : ∀ g ∈ ({unit (Y a)} : Multiset Window), 0 ≤ g := fun g hg => by
      rw [Multiset.mem_singleton.mp hg]; exact unit_nonneg _
    have hb := (base_loss h hij hW (unit_nonneg (Y a)) (others_nonneg Y a) hone (by rwa [← hs])).1
    rw [← hs, div_le_iff₀ h0] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hm)
    have h1 : mass i j ν W {unit (Y a)} = two i j ν (unit (Y a)) W := by simp [mass, two]
    have hva := hv a
    rw [h1, div_le_iff₀ (by linarith)]
    change pole i j ν W (Y a) ≤ _
    nlinarith [hq a]
  rw [mass_blend]
  calc _ ≤ ∑ _a : Fin n, (n : ℝ)⁻¹ * (101 / 100 * mass i j ν W (chosen Y)) := sum_le_sum fun a _ => by
        refine (mul_le_mul_of_nonneg_left (key a) (inv_nonneg.mpr
          (mul_nonneg hn'.le (hq a).le))).trans_eq ?_
        have := (hq a).ne'
        field_simp
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Two more weighted labels never gain more than a small factor. -/
theorem blend_two_le : mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) ≤
    103 / 100 * mass i j ν W (chosen Y) := by
  have hb := blend_nonneg hq
  have hm := mass_nonneg h hij hW (chosen_nonneg Y)
  have h1 := blend_le h hij hW hn hq hv
  rcases hm.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at h1 ⊢
    have h2 := mass_cons_le h hij hW hb (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)
    have h3 := mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)
    rwa [le_antisymm h1 h3, mul_zero] at h2
  have h2 := (base_loss (P := {blend i j ν W Y}) h hij hW hb (by simpa using hb) (chosen_nonneg Y)
    (Q := chosen Y))
  have h3 := mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)
  rcases h3.eq_or_lt with h4 | h4
  · have h5 := mass_cons_le h hij hW hb (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)
    rw [← h4, mul_zero] at h5
    exact h5.trans (by positivity)
  have h5 := (h2 (by rwa [Multiset.singleton_add])).1
  rw [Multiset.singleton_add, div_le_div_iff₀ h4 h0] at h5
  have h6 : mass i j ν W (blend i j ν W Y ::ₘ chosen Y) * mass i j ν W (blend i j ν W Y ::ₘ chosen Y) ≤
      101 / 100 * mass i j ν W (chosen Y) * (101 / 100 * mass i j ν W (chosen Y)) :=
    mul_le_mul h1 h1 h3 (by positivity)
  refine le_of_mul_le_mul_right (h5.trans (h6.trans ?_)) h0
  nlinarith [mul_pos h0 h0]

include hP hk in
/-- If the second label at each chosen site loses one half in the presence of `P`, then the
choice has a defect. -/
theorem blend_two_small (ha : ∀ a, mass i j ν W (unit (Y a) ::ₘ unit (Y a) ::ₘ P) ≤
      1 / 2 * pole i j ν W (Y a) * mass i j ν W (unit (Y a) ::ₘ P))
    (hm : 0 < mass i j ν W (P + chosen Y)) :
    mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) ≤
      24 / 25 * mass i j ν W (chosen Y) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := blend_nonneg hq
  have h0 := mass_base_pos h hij hW hP (chosen_nonneg Y) hm
  have h1 := blend_le h hij hW hn hq hv
  have h2 := (base_loss h hij hW hb hP (chosen_nonneg Y) hm).2
  have h3 : mass i j ν W (blend i j ν W Y ::ₘ (P + chosen Y)) / mass i j ν W (P + chosen Y) ≤
      1 / 2 := by
    rw [div_le_iff₀ hm, mass_blend]
    have key (a : Fin n) : mass i j ν W (unit (Y a) ::ₘ (P + chosen Y)) ≤
        1 / 2 * pole i j ν W (Y a) * mass i j ν W (P + chosen Y) := by
      have hs : P + chosen Y = others Y a + (unit (Y a) ::ₘ P) := by
        rw [chosen_split Y a, ← Multiset.singleton_add (unit (Y a)) P]
        abel
      rw [hs] at hm ⊢
      have hQ : ∀ g ∈ unit (Y a) ::ₘ P, 0 ≤ g := Multiset.forall_mem_cons.mpr ⟨unit_nonneg _, hP⟩
      have h4 := (base_loss h hij hW (unit_nonneg (Y a)) (others_nonneg Y a) hQ hm).1
      have h5 := mass_base_pos h hij hW (others_nonneg Y a) hQ hm
      rw [div_le_iff₀ hm] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ h5).mpr (ha a)) hm.le)
    calc _ ≤ ∑ _a : Fin n, (n : ℝ)⁻¹ * (1 / 2 * mass i j ν W (P + chosen Y)) := sum_le_sum fun a _ => by
          refine (mul_le_mul_of_nonneg_left (key a) (inv_nonneg.mpr
            (mul_nonneg hn'.le (hq a).le))).trans_eq ?_
          have := (hq a).ne'
          field_simp
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have h4 : 0 ≤ mass i j ν W (blend i j ν W Y ::ₘ chosen Y) / mass i j ν W (chosen Y) :=
    div_nonneg (mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)) h0.le
  have h5 : 0 ≤ (mass i j ν W (blend i j ν W Y ::ₘ chosen Y) / mass i j ν W (chosen Y)) ^ 2 -
      mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) / mass i j ν W (chosen Y) := by
    have := (sq_nonneg _).trans h2
    by_contra hneg
    rcases (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card).eq_or_lt with hp | hp
    · have hP0 : P = 0 := Multiset.card_eq_zero.mp (by exact_mod_cast hp.symm)
      have h6 := (base_loss (P := {blend i j ν W Y}) (f := blend i j ν W Y) h hij hW hb
        (by simpa using hb) (chosen_nonneg Y))
      rcases (mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)).eq_or_lt
        with h7 | h7
      · have h8 := mass_cons_le h hij hW hb (Multiset.forall_mem_cons.mpr ⟨hb, chosen_nonneg Y⟩)
        rw [← h7, mul_zero] at h8
        rw [← h7, zero_div] at hneg
        have := div_nonpos_of_nonpos_of_nonneg h8 h0.le
        norm_num at hneg
        linarith
      · have h8 := (h6 (by rwa [Multiset.singleton_add])).2
        rw [Multiset.card_singleton, Nat.cast_one, one_mul] at h8
        exact hneg ((sq_nonneg _).trans h8)
    · exact hneg (nonneg_of_mul_nonneg_right this hp)
  have h6 := h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (P.card : ℝ) ≤ 4) h5)
  have h7 := real_step h4 ((div_le_iff₀ h0).mpr h1) h3 h6
  exact (div_le_iff₀ h0).mp h7

end Tuple

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
