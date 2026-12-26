module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Product

/-! Sharper degree dependence of the exponential in a pure order. In particular a
quadratic perturbation costs one fourth of a power per slot, slow/fold.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {b l n : ℕ}

theorem bell_count (hb : 1 ≤ b) (hb' : b ≤ 3) (hl : 1 ≤ l) :
    (l.uniformBell b : ℝ) ≤ (81 * (l:ℝ)^(b-1))^l := by
  have h₀ : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have h₁ : l.uniformBell b * l.factorial ≤ (l*b)^(l*b) := by
    refine le_trans ?_ (Nat.factorial_le_pow _)
    rw [← Nat.uniformBell_mul_eq l (n := b) (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (l.uniformBell b:ℝ) * l.factorial ≤ ((l:ℝ)*b)^(l*b) := by exact_mod_cast h₁
  have ht : (b:ℝ)^b ≤ 27 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg b) (by exact_mod_cast hb' : (b:ℝ) ≤ 3) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hb').trans_eq (by norm_num))
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < l^l by positivity)
  calc _ ≤ (l.uniformBell b:ℝ) * (3^l * l.factorial) :=
          mul_le_mul_of_nonneg_left (Table.pow_le_factorial _) (Nat.cast_nonneg _)
    _ = 3^l * ((l.uniformBell b:ℝ) * l.factorial) := by ring
    _ ≤ 3^l * (((l:ℝ)*b)^(l*b)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (3 * ((l:ℝ)^b * (b:ℝ)^b))^l := by rw [mul_comm l b,pow_mul]; simp only [mul_pow]
    _ ≤ (3 * ((l:ℝ)^b * 27))^l := by gcongr
    _ = _ := by
      rw [← mul_pow,show (l:ℝ)^b = (l:ℝ)^(b-1)*l from (pow_sub_one_mul (by omega) _).symm]
      ring

theorem bell_div (hb : 1 ≤ b) (hb' : b ≤ 3) (hl : 1 ≤ l) :
    (l.uniformBell b : ℝ) / (l.factorial:ℝ)^(((b:ℝ)-1)/2) ≤
      (243 * (l:ℝ)^(((b:ℝ)-1)/2))^l := by
  have h₀ : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hf : (0:ℝ) < l.factorial := Nat.cast_pos.mpr l.factorial_pos
  let p := ((b:ℝ)-1)/2
  have hp : 0 ≤ p := by unfold p; linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]
  have hp' : p ≤ 1 := by unfold p; linarith [show (b:ℝ) ≤ 3 by exact_mod_cast hb']
  have h₁ : ((l:ℝ)^p)^l ≤ 3^l * (l.factorial:ℝ)^p := by
    rw [← Real.rpow_mul_natCast h₀.le,mul_comm,Real.rpow_natCast_mul h₀.le]
    have h := Real.rpow_le_rpow (by positivity) (Table.pow_le_factorial l) hp
    rw [Real.mul_rpow (by positivity) hf.le] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (n := l) (by norm_num : (1:ℝ) ≤ 3)) hp'
  have e : (l:ℝ)^(b-1) = (l:ℝ)^p * (l:ℝ)^p := by
    rw [← Real.rpow_add h₀,← Real.rpow_natCast,Nat.cast_sub hb]
    unfold p
    congr 1
    push_cast
    ring
  rw [div_le_iff₀ (by positivity)]
  refine (bell_count hb hb' hl).trans ?_
  rw [e,← mul_assoc,mul_pow]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (81 * (l:ℝ)^p)^l)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show 81 * (l:ℝ)^p * 3 = 243 * (l:ℝ)^p by ring]

open Tensor Table.Symmetric

/-- A norm bound and a small operator norm for an ordinary derivative block. -/
structure Pure {V : Type} [Fintype V] (r b : ℕ) (A : (Fin b → V) → ℝ) (g : ℝ) : Prop where
  low : 1 ≤ b
  high : b ≤ 3
  symm : IsSymmetric A
  price : ∃ M : ℝ, square A ≤ M ∧
    (2 ≤ b → ∃ a, OpBound a A (M * (2*(r:ℝ))^(-100:ℝ))) ∧
      486 * M * (2*(r:ℝ))^(((b:ℝ)-1)/2) ≤ g^b

variable {V ι : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] {r : ℕ} {g : ℝ}
  {A : (Fin b → V) → ℝ}

theorem Pure.removal_bound (h : Pure r b A g) (hg : 0 ≤ g)
    (hi : Fintype.card ι ≤ 2*r) :
    square (fun x : ι → V => removal (layerAt b A x) univ) ≤ g ^ Fintype.card ι := by
  by_cases h₀ : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp h₀
    have he (x : ι → V) : removal (layerAt b A x) univ = 1 := by
      rw [univ_eq_empty]
      exact expo_empty (-(layer b A x))
    simp_rw [he]
    simp [square]
  by_cases hd : b ∣ Fintype.card ι
  swap
  · have he (x : ι → V) : removal (layerAt b A x) univ = 0 :=
      removal_layer_eq_zero _ _ (by rwa [card_univ])
    simp only [square,he,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,Real.sqrt_zero]
    exact pow_nonneg hg _
  obtain ⟨l,hl⟩ := hd
  rw [mul_comm] at hl
  have hl₁ : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr fun hz => by simp [hz,h₀] at hl
  have hl₂ : l ≤ 2*r := (Nat.le_mul_of_pos_right _ h.low).trans (hl ▸ hi)
  have hl' : (l:ℝ) ≤ 2*r := by exact_mod_cast hl₂
  have hl'' : (0:ℝ) < l := Nat.cast_pos.mpr hl₁
  obtain ⟨M,hM,hop,hg'⟩ := h.price
  have hM' := (square_nonneg A).trans hM
  let a : Fin b := ⟨0,h.low⟩
  have hop' (hb : 2 ≤ b) : OpBound a A (M * (l:ℝ)^(-100:ℝ)) := by
    obtain ⟨a',ha'⟩ := hop hb
    exact (ha'.of_symmetric h.symm a).mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hl'' hl' (by norm_num)) hM')
  let p := ((b:ℝ)-1)/2
  have hp : 0 ≤ p := by unfold p; linarith [show (1:ℝ) ≤ b by exact_mod_cast h.low]
  rw [square_removal h.low hl h.symm]
  calc _ ≤ (l.uniformBell b:ℝ) * (2^l*M^l / (l.factorial:ℝ)^p) :=
          mul_le_mul_of_nonneg_left (symmetric_power_le h.low h.high hl₁ h.symm hM a hop')
            (Nat.cast_nonneg _)
    _ = (l.uniformBell b:ℝ)/(l.factorial:ℝ)^p * (2^l*M^l) := by ring
    _ ≤ (243*(l:ℝ)^p)^l * (2^l*M^l) := mul_le_mul_of_nonneg_right
          (bell_div h.low h.high hl₁) (by positivity)
    _ = (486*M*(l:ℝ)^p)^l := by rw [← mul_pow,← mul_pow]; ring
    _ ≤ (g^b)^l := pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl''.le hl' hp) (by positivity)).trans hg') _
    _ = _ := by rw [← pow_mul,mul_comm b l,hl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
