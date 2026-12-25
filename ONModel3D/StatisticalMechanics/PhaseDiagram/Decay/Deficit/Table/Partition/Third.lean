module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Plain

/-! The table corrected to the third order in its own mean: with the marked slot in one of
the low orders written apart, all five factors have the same growth. slow/stitch.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (joint)

variable {V Ω : Type} [Fintype V]

/-- The exponential of one low order, with the marked slot. -/
theorem Bounds.grows_lay : ∃ C ≥ (1:ℝ), ∀ {J V Ω : Type} [DecidableEq J] [Fintype V]
    [DecidableEq V] {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ} {a b θ : ℝ},
    Bounds E E₀ Q H L j a b θ → 0 ≤ b → 0 ≤ θ → ∀ r, 1 ≤ r → r ≤ 3 → ∀ s : J,
      Grows ((lay E E₀ Q r).act (marked H L s)).exp.mass 1 (factor (C * b) θ s) j := by
  obtain ⟨C, hC, key⟩ := Bounds.lay_plain
  refine ⟨2 * C, by linarith, ?_⟩
  intro J V Ω _ _ _ E E₀ Q H L j a b θ h hb hθ r hr hr3 s A hA
  refine ⟨Family.mass_nonneg _ _, ?_⟩
  have C0 : 0 ≤ C := zero_le_one.trans hC
  have Cb : 0 ≤ C * b := mul_nonneg C0 hb
  rw [prod_factor, one_mul]
  by_cases hs : s ∈ A
  swap
  · rw [ite_eq_right hs, one_mul]
    refine (key h hb r hr hr3 s A hs hA).trans (mul_le_mul_of_nonneg_right ?_ (third_nonneg _))
    exact pow_le_pow_left₀ Cb (by nlinarith) _
  rw [ite_eq_left hs]
  set B := A.erase s with hB
  have n : s ∉ B := notMem_erase s A
  have hAB : insert s B = A := insert_erase hs
  have card : #A = #B + 1 := by rw [← hAB, card_insert_of_notMem n]
  have term (S) (hS : S ∈ B.powerset) :
      slot s ((lay E E₀ Q r).act (marked H L s)).mass S *
        ((lay E E₀ Q r).act (marked H L s)).exp.mass (B \ S) ≤
          θ * (C * b) ^ #A * third #A := by
    have hS := mem_powerset.1 hS
    have nS : s ∉ S := fun k => n (hS k)
    have top : 0 ≤ θ * (C * b) ^ #A * third #A :=
      mul_nonneg (mul_nonneg hθ (pow_nonneg Cb _)) (third_nonneg _)
    rw [slot_apply _ nS]
    have cS : #(insert s S) = #S + 1 := card_insert_of_notMem nS
    by_cases c : #S + 1 = r
    · have m : ((lay E E₀ Q r).act (marked H L s)).mass (insert s S) ≤ θ * b ^ r := by
        have m := mass_marked (K := lay E E₀ Q r) (A := insert s S)
          (T := fun y => -gap E E₀ Q y) (H := H) (L := L) (a := s) (c := b ^ r) (θ := θ)
          (fun e y => ?_) ?_ fun k => ?_
        · rwa [ite_eq_left (mem_insert_self s S)] at m
        · have : Nonempty (Fin #(insert s S)) := ⟨⟨0, by omega⟩⟩
          rw [gap_equiv, lay, ite_eq_left (cS.trans c), gap, neg_sub]
        · rw [size_act_neg]
          have := h.low r hr hr3
          have q : #(insert s S) = r := cS.trans c
          rw [q]; exact this
        · rw [size_act_neg]
          have q : #(insert s S) = r := cS.trans c
          revert k
          rw [q]; exact h.low' r hr hr3
      have p := key h hb r hr hr3 s (B \ S) (fun k => n (sdiff_subset k))
        ((card_le_card sdiff_subset).trans (by omega))
      refine (mul_le_mul m p (Family.mass_nonneg _ _) (by positivity)).trans ?_
      have cB : #A = r + #(B \ S) := by
        have := card_sdiff_add_card_eq_card hS
        omega
      calc _ = θ * (b ^ r * (C * b) ^ #(B \ S)) * third #(B \ S) := by ring
        _ ≤ θ * ((C * b) ^ r * (C * b) ^ #(B \ S)) * third #A := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hb (le_mul_of_one_le_left hb hC) r) (pow_nonneg Cb _)) hθ)
              (third_mono (by omega)) (third_nonneg _) (by positivity)
        _ = _ := by rw [← pow_add, ← cB]
    · have z : ((lay E E₀ Q r).act (marked H L s)).mass (insert s S) = 0 := by
        have : lay E E₀ Q r (insert s S) = fun _ => 0 := by
          ext y; exact ite_eq_right fun k => c (cS.symm.trans k)
        rw [Family.mass, Family.act, this]
        simp [size, act]
      rw [z, zero_mul]; exact top
  have k := Family.mass_exp_insert ((lay E E₀ Q r).act (marked H L s)) n
  rw [hAB] at k
  refine k.trans ((sum_le_sum term).trans ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul]
  have two : ((2 ^ #B : ℕ) : ℝ) ≤ 2 ^ #A := by
    push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ 2 ^ #A * (θ * (C * b) ^ #A * third #A) := mul_le_mul_of_nonneg_right two
        (mul_nonneg (mul_nonneg hθ (pow_nonneg Cb _)) (third_nonneg _))
    _ = _ := by rw [show 2 * C * b = 2 * (C * b) by ring, mul_pow 2 (C * b)]; ring

/-- The growth of the corrected table on all blocks. -/
theorem Bounds.grows : ∃ C ≥ (1:ℝ), ∀ {J V Ω : Type} [DecidableEq J] [Fintype V]
    [DecidableEq V] {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ} {a b θ : ℝ},
    Bounds E E₀ Q H L j a b θ → LinearOn E Q → 0 ≤ a → 0 ≤ b → 0 ≤ θ → ∀ s : J,
      Grows ((meanTable (fun n => n ≤ 3) E E Q).act (marked H L s)).mass a
        (factor (C * b) θ s) j := by
  obtain ⟨C, hC, key⟩ := Bounds.grows_lay
  refine ⟨16 * C, by linarith, ?_⟩
  intro J V Ω _ _ _ E E₀ Q H L j a b θ h hE ha hb hθ s
  have C0 : 0 ≤ C := zero_le_one.trans hC
  have Cb : 0 ≤ C * b := mul_nonneg C0 hb
  let t (n : ℕ) (i : J) : ℝ := 2 ^ n * factor (C * b) θ s i
  have f0 (i : J) : 0 ≤ factor (C * b) θ s i := factor_nonneg Cb hθ s i
  have t0 (n : ℕ) (i : J) : 0 ≤ t n i := mul_nonneg (by positivity) (f0 i)
  have up (n : ℕ) (i : J) : factor b θ s i ≤ t n i := by
    have h1 : factor b θ s i ≤ factor (C * b) θ s i := by
      have : b ≤ C * b := le_mul_of_one_le_left hb hC
      unfold factor; split_ifs <;> gcongr
    exact h1.trans (le_mul_of_one_le_left (f0 i) (one_le_pow₀ (by norm_num)))
  have up' (n : ℕ) (i : J) : factor (C * b) θ s i ≤ t n i :=
    le_mul_of_one_le_left (f0 i) (one_le_pow₀ (by norm_num))
  have st (n : ℕ) : (fun i => 2 * t n i) = t (n + 1) := by
    ext i; simp only [t, pow_succ]; ring
  have l (r) (hr : 1 ≤ r) (hr3 : r ≤ 3) (n) := (key h hb hθ r hr hr3 s).mono zero_le_one f0 (up' n)
  have g1 := (l 2 (by norm_num) (by norm_num) 0).mass (l 3 (by norm_num) le_rfl 0) zero_le_one
    zero_le_one (t0 0)
  rw [st, mul_one] at g1
  have g2 := (l 1 le_rfl (by norm_num) 1).mass g1 zero_le_one zero_le_one (t0 1)
  rw [st, mul_one] at g2
  have g3 := ((h.grows_high hb hθ s).mono zero_le_one (factor_nonneg hb hθ s) (up 2)).mass g2
    zero_le_one zero_le_one (t0 2)
  rw [st, mul_one] at g3
  have g4 := ((h.grows_first s).mono ha (factor_nonneg hb hθ s) (up 3)).mass g3 ha zero_le_one
    (t0 3)
  rw [st, mul_one] at g4
  rw [mean_third_split E₀ hE]
  simp only [Family.act_mul, Family.act_exp]
  have e : t 4 = factor (16 * C * b) θ s := by
    ext i; simp only [t, factor]; split_ifs <;> ring
  rw [← e]
  exact g4

/-- The mean of the corrected table, with the matrix `H` in all slots, and with `L` in one. -/
theorem mean_third_bound : ∃ C ≥ (1:ℝ), ∀ {V Ω : Type} [Fintype V] [DecidableEq V]
    {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {H L : V → V → ℝ} {j : ℕ} {a b θ : ℝ},
    Bounds E E₀ Q H L j a b θ → LinearOn E Q → 0 ≤ a → 0 ≤ b → 0 ≤ θ → ∀ n ≤ j,
      size (act (fun _ : Fin n => H) fun x => E (Tensor.third E Q x)) ≤
        a * (C * b) ^ n * third n ∧
      ∀ k : Fin n, size (act (marked H L k) fun x => E (Tensor.third E Q x)) ≤
        θ * (a * (C * b) ^ n * third n) := by
  obtain ⟨C, hC, key⟩ := Bounds.grows
  refine ⟨C, hC, ?_⟩
  intro V Ω _ _ E E₀ Q H L j a b θ h hE ha hb hθ n hn
  have T {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Fin n) (y : Fin n → V) :
      E (removed (fun n => n ≤ 3) E Q (y ∘ e)) = E (Tensor.third E Q y) := by
    rw [removed_equiv, third_eq]
  constructor
  · let A : Finset (Fin (n+1)) := univ.erase (Fin.last n)
    have hA : #A = n := by simp [A]
    let e : {i // i ∈ A} ≃ Fin n := A.equivFinOfCardEq hA
    have g := (key h hE ha hb hθ (Fin.last n) A (by omega)).2
    rw [prod_factor, ite_eq_right (notMem_erase _ _), one_mul, hA] at g
    rw [size_relabel e _ (T' := fun y => E (removed (fun n => n ≤ 3) E Q y)) (T e)]
    refine le_of_eq_of_le ?_ g
    refine congrArg (fun M => size (act M _)) (funext fun i => ?_)
    rw [marked, Function.update_of_ne (ne_of_mem_erase i.2)]
  · intro k
    let e : {i // i ∈ (univ : Finset (Fin n))} ≃ Fin n := Equiv.subtypeUnivEquiv mem_univ
    have g := (key h hE ha hb hθ k univ (by simpa using hn)).2
    rw [prod_factor, ite_eq_left (mem_univ k), card_univ, Fintype.card_fin] at g
    rw [size_relabel e _ (T' := fun y => E (removed (fun n => n ≤ 3) E Q y)) (T e)]
    refine (le_of_eq_of_le ?_ g).trans (le_of_eq (by ring))
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
