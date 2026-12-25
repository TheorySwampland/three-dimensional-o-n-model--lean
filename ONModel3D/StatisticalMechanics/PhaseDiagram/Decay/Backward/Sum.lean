module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Freeze

/-! The sum over all choices of one hundred sites, replica/reserve.md, section
每个点先冻结一枚. A set of sites on which most pairs of double labels are independent and
averaged labels are free contains a site at which the second label keeps one half of its
mass in the presence of any given table with at most four labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Finset
open Duration (Window unit unit_nonneg)
open Threshold (BoundaryState)
open Decay.Graph.State (mass two)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {P Q : Multiset Window} {S : Finset Site} {n : ℕ} {e c : ℝ}

theorem mass_empty (W : Window) : mass i j ν W 0 = 1 := by
  simp [mass]

/-- Every further label costs at most a factor. -/
theorem mass_add_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hP : ∀ g ∈ P, 0 ≤ g)
    (hc : 0 ≤ c) (hQ : ∀ g ∈ Q, 0 ≤ g ∧ two i j ν g W ≤ c) :
    mass i j ν W (Q + P) ≤ c ^ Q.card * mass i j ν W P := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons g Q ih =>
    obtain ⟨hg, hQ⟩ := Multiset.forall_mem_cons.mp hQ
    have hQP : ∀ u ∈ Q + P, 0 ≤ u := fun u hu => (Multiset.mem_add.mp hu).elim (fun h => (hQ u h).1) (hP u)
    rw [Multiset.cons_add, Multiset.card_cons, pow_succ', mul_assoc]
    exact (mass_cons_le h hij hW hg.1 hQP).trans
      (mul_le_mul hg.2 (ih hQ) (mass_nonneg h hij hW hQP) hc)

theorem heap_nonneg (S : Finset Site) : 0 ≤ heap S := sum_nonneg fun y _ => unit_nonneg y

/-- Averaged labels keep almost all of the mass. -/
theorem heap_le {A : ℕ} (hc : 0 ≤ c) (hs : ∀ Q : Multiset Window, (∀ g ∈ Q, 0 ≤ g) → Q.card ≤ A →
      c * mass i j ν W Q ≤ mass i j ν W (heap S ::ₘ Q)) (hP : ∀ g ∈ P, 0 ≤ g) (n : ℕ)
    (hn : P.card + n ≤ A + 1) :
    c ^ n * mass i j ν W P ≤ mass i j ν W (P + Multiset.replicate n (heap S)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by omega)) hc).trans (hs _ (fun g hg => ?_) (by
      rw [Multiset.card_add, Multiset.card_replicate]
      omega))
    rcases Multiset.mem_add.mp hg with h | h
    exacts [hP g h, Multiset.eq_of_mem_replicate h ▸ heap_nonneg S]

theorem number_step {l u s G : ℝ} (hs : 0 < s) (hl : 199 / 200 ≤ l) (hu : u ≤ 503 / 500)
    (hG : l * s ≤ G * u)
    (h : 99 / 100 * (l * s) ≤ 24 / 25 * (u * s) + 7 / 100 * (u * (s - G))) : False := by
  nlinarith

/-- The number of choices and the two bounds of the powers. -/
theorem number_power : (199 / 200 : ℝ) ≤ (1 - 1 / 20000) ^ 100 ∧
    ((1 : ℝ) + 1 / 20000) ^ 100 ≤ 503 / 500 := by
  constructor <;> norm_num

/-- replica/reserve.md, the end of the proof of (1). -/
theorem freeze (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hP : ∀ g ∈ P, 0 ≤ g)
    (hk : P.card ≤ 4) (hm : 0 < mass i j ν W P) (hS : S.Nonempty)
    (hq : ∀ y ∈ S, 0 < pole i j ν W y)
    (hv : ∀ y ∈ S, 100 / 101 ≤ two i j ν (unit y) W ∧ two i j ν (unit y) W ≤ 1 + 1 / 20000)
    (ha : ∀ y ∈ S, mass i j ν W (unit y ::ₘ unit y ::ₘ P) ≤
      1 / 2 * pole i j ν W y * mass i j ν W (unit y ::ₘ P))
    (hs : ∀ Q : Multiset Window, (∀ g ∈ Q, 0 ≤ g) → Q.card ≤ 103 →
      (1 - 1 / 20000) * S.card * mass i j ν W Q ≤ mass i j ν W (heap S ::ₘ Q))
    (hp : (1 - 1 / 20000) * (S.card : ℝ) ^ 2 ≤ ∑ y ∈ S, ∑ y' ∈ S,
      (pole i j ν W y)⁻¹ * (pole i j ν W y')⁻¹ *
        mass i j ν W {unit y, unit y, unit y', unit y'}) : False := by
  classical
  let T := Fintype.piFinset fun _ : Fin (98 + 2) => S
  let G := T.filter fun Y => 0 < mass i j ν W (P + chosen Y)
  let r : ℝ := 1 - 1 / 20000
  let u : ℝ := (1 + 1 / 20000) ^ 100
  have hr : 0 ≤ r := by norm_num [r]
  have hu0 : 0 < u := by positivity
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hrS : 0 ≤ r * S.card := mul_nonneg hr hcard.le
  have hT : (T.card : ℝ) = (S.card : ℝ) ^ 100 := by
    simp only [T, Fintype.card_piFinset_const, Nat.cast_pow]
  have mem {Y : Fin (98 + 2) → Site} (hY : Y ∈ T) (a) : Y a ∈ S := Fintype.mem_piFinset.mp hY a
  have upper (Y) (hY : Y ∈ T) {P : Multiset Window} (hP : ∀ g ∈ P, 0 ≤ g) :
      mass i j ν W (P + chosen Y) ≤ u * mass i j ν W P := by
    have h1 := mass_add_le (Q := chosen Y) (c := 1 + 1 / 20000) h hij hW hP (by norm_num)
      fun g hg => by
        refine ⟨chosen_nonneg Y g hg, ?_⟩
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hg
        exact (hv _ (mem hY a)).2
    rwa [chosen_card, add_comm] at h1
  have upper₀ (Y) (hY : Y ∈ T) : mass i j ν W (chosen Y) ≤ u := by
    have := upper Y hY (P := 0) (by simp)
    rwa [zero_add, mass_empty, mul_one] at this
  -- the choices whose mass does not vanish
  have hG : r ^ 100 * (S.card : ℝ) ^ 100 ≤ G.card * u := by
    have h1 := heap_le (P := P) hrS hs hP 100 (by omega)
    rw [← sum_chosen P S 100] at h1
    have h2 : ∑ Y ∈ T, mass i j ν W (P + chosen Y) ≤ G.card * (u * mass i j ν W P) := by
      rw [← sum_filter_add_sum_filter_not T fun Y => 0 < mass i j ν W (P + chosen Y)]
      have h3 : ∑ Y ∈ T.filter fun Y => ¬0 < mass i j ν W (P + chosen Y),
          mass i j ν W (P + chosen Y) ≤ 0 :=
        sum_nonpos fun Y hY => not_lt.mp (mem_filter.mp hY).2
      have h4 : ∑ Y ∈ G, mass i j ν W (P + chosen Y) ≤ G.card * (u * mass i j ν W P) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun Y hY => upper Y (mem_filter.mp hY).1 hP
      linarith
    have h5 := h1.trans h2
    rw [mul_pow, ← mul_assoc] at h5
    exact le_of_mul_le_mul_right h5 hm
  -- the upper bound of the second moment
  have hup : ∑ Y ∈ T, mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) ≤
      24 / 25 * (u * (S.card : ℝ) ^ 100) + 7 / 100 * (u * ((S.card : ℝ) ^ 100 - G.card)) := by
    have h1 (Y) (hY : Y ∈ T) : mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) ≤
        24 / 25 * u + if 0 < mass i j ν W (P + chosen Y) then 0 else 7 / 100 * u := by
      have hq' (a) := hq _ (mem hY a)
      have hv' (a) := (hv _ (mem hY a)).1
      have h2 := upper₀ Y hY
      split_ifs with hp
      · have := blend_two_small h hij hW hP hk (by norm_num) hq' hv' (fun a => ha _ (mem hY a)) hp
        rw [add_zero]
        exact this.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      · have := blend_two_le h hij hW (by norm_num) hq' hv'
        exact this.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hT, ← sum_filter_add_sum_filter_not T
      fun Y => 0 < mass i j ν W (P + chosen Y), sum_congr rfl fun Y hY =>
        ite_eq_left (mem_filter.mp hY).2, sum_const_zero, zero_add, sum_congr rfl fun Y hY =>
          ite_eq_right (mem_filter.mp hY).2, sum_const, nsmul_eq_mul]
    have h3 : (G.card : ℝ) + (T.filter fun Y => ¬0 < mass i j ν W (P + chosen Y)).card = T.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := T) fun Y => 0 < mass i j ν W (P + chosen Y)
    rw [hT] at h3
    rw [show ((T.filter fun Y => ¬0 < mass i j ν W (P + chosen Y)).card : ℝ) =
      (S.card : ℝ) ^ 100 - G.card by linarith]
    ring
  -- the lower bound of the second moment
  let c (y : Site) := (pole i j ν W y)⁻¹
  let X := ∑ y ∈ S, ∑ y' ∈ S, c y * c y' * mass i j ν W
    (({unit y, unit y, unit y', unit y'} : Multiset Window) + Multiset.replicate 98 (heap S))
  have hc (y) (hy : y ∈ S) : 0 < c y := inv_pos.mpr (hq y hy)
  have hquad (y y' : Site) : ∀ g ∈ ({unit y, unit y, unit y', unit y'} : Multiset Window), 0 ≤ g :=
    fun g hg => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact unit_nonneg _
  have hX : r ^ 99 * (S.card : ℝ) ^ 100 ≤ X := by
    have h1 : (r * S.card) ^ 98 * (r * (S.card : ℝ) ^ 2) ≤ X := by
      refine (mul_le_mul_of_nonneg_left hp (pow_nonneg hrS 98)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun y hy => ?_
      rw [mul_sum]
      refine sum_le_sum fun y' hy' => ?_
      have h2 := heap_le (P := {unit y, unit y, unit y', unit y'}) hrS hs (hquad y y') 98 (by simp)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos (hc y hy) (hc y' hy')).le
      exact (le_of_eq (by simp only [c]; ring)).trans h3
    refine (le_of_eq ?_).trans h1
    ring
  have hlow : 99 / 100 * X ≤
      ∑ Y ∈ T, mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) := by
    have h1 (Y) (hY : Y ∈ T) : ∑ a, ∑ b ∈ univ.erase a, (1 / 10000 : ℝ) * (c (Y a) * c (Y b) *
        mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y)) ≤
          mass i j ν W (blend i j ν W Y ::ₘ blend i j ν W Y ::ₘ chosen Y) := by
      rw [mass_blend_blend]
      refine sum_le_sum fun a _ => ?_
      refine (le_of_eq (sum_congr rfl fun b _ => ?_)).trans (sum_le_sum_of_subset_of_nonneg
        (erase_subset a univ) fun b _ _ => ?_)
      · simp only [c, mul_inv]
        push_cast
        ring
      · have h2 := hq _ (mem hY a)
        have h3 := hq _ (mem hY b)
        have h4 := mass_nonneg h hij hW (P := unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y)
          (Multiset.forall_mem_cons.mpr ⟨unit_nonneg _, Multiset.forall_mem_cons.mpr
            ⟨unit_nonneg _, chosen_nonneg Y⟩⟩)
        positivity
    refine le_trans (le_of_eq ?_) (sum_le_sum h1)
    rw [sum_comm]
    have h2 (a : Fin (98 + 2)) : ∑ Y ∈ T, ∑ b ∈ univ.erase a, (1 / 10000 : ℝ) * (c (Y a) * c (Y b) *
        mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y)) = 99 / 10000 * X := by
      rw [sum_comm]
      have h3 (b) (hb : b ∈ univ.erase a) : ∑ Y ∈ T, (1 / 10000 : ℝ) * (c (Y a) * c (Y b) *
          mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y)) = 1 / 10000 * X := by
        rw [← mul_sum]
        exact congrArg _ (sum_doubled c S (ne_of_mem_erase hb).symm)
      rw [sum_congr rfl h3, sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
      ring
    rw [sum_congr rfl fun a _ => h2 a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hs0 : (0 : ℝ) < (S.card : ℝ) ^ 100 := by positivity
  refine number_step hs0 number_power.1 number_power.2 hG (le_trans ?_ (hlow.trans hup))
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right ?_ hs0.le) hX) (by norm_num)
  exact pow_le_pow_of_le_one hr (by norm_num [r]) (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
