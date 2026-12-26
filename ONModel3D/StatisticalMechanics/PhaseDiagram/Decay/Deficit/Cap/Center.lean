module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Translate

/-! The low correction as a logarithm. Division by the posterior mass uses its
own increment as the coefficient of the values at the start, slow/cap.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset

open Table.Partition (Family Series part LinearOn cumul loga loga_expo mean_change cumul_apply
  cumulant_block appell_eq removed_block exists_extend)
open Table.Partition (expo)

variable {r : ℕ} {B : Finset (Fin r)} {V W Ω : Type} {M : Fin r → V → Prop}
    {E E₀ : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {e : Fin r} {u a d : ℝ}

/-- Appell means in a second state, with the slot restrictions. -/
def relative (E₀ E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (M : Fin r → V → Prop) :
    Family (Fin r) V :=
  fun D x => mask M D x * E (Tensor.appell E₀ Q x)

theorem relative_log (M : Fin r → V → Prop) (E₀ : (Ω → ℝ) → ℝ)
    (hE : LinearOn E Q) (h1 : E (fun _ => 1) = 1) (hB : B.Nonempty) (x : ↥B → V) :
    logBlock (relative E₀ E Q M) B x = mask M B x * (Tensor.joint E Q x - Tensor.joint E₀ Q x) := by
  have hV : Nonempty V := hB.elim fun i hi => ⟨x ⟨i,hi⟩⟩
  obtain ⟨y,rfl⟩ := exists_extend x
  let q (i : Fin r) := Q (y i)
  have h (D : Finset (Fin r)) :
      E (Tensor.appell E₀ Q (fun i : ↥D => y i)) = expo (cumul E q - cumul E₀ q) D := by
    rw [appell_eq,← mean_change (hE _ y) h1]
    exact congrArg E (funext fun ω => (removed_block (fun _ => True) E₀ Q y D ω).symm)
  let X : Family (Fin r) V := fun _ z => E (Tensor.appell E₀ Q z)
  have h₂ : logBlock X B (fun i => y i) =
      Tensor.joint E Q (fun i : ↥B => y i) - Tensor.joint E₀ Q (fun i : ↥B => y i) := by
    have he : logBlock X B (fun i => y i) = loga (expo (cumul E q - cumul E₀ q)) B := by
      unfold logBlock loga
      refine sum_congr rfl fun π _ => congrArg₂ (· * ·) rfl ?_
      refine prod_congr rfl fun D hD => ?_
      rw [Family.at_extend _ y (π.subset hD)]
      exact h D
    rw [he,loga_expo _ hB,Series.sub_apply]
    unfold q
    rw [cumul_apply,cumul_apply,cumulant_block _ _ _ hB,cumulant_block _ _ _ hB]
  rw [← h₂,logBlock_eq,logBlock_eq,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [relative,X,prod_mul_distrib,← mask_part]
  ring

variable [Fintype V] [DecidableEq V]

theorem major_ratio {n : Type} [Fintype n] [DecidableEq n] (ha : 1 ≤ a) (hd : 0 ≤ d)
    (hu : 0 ≤ u) {X Y : W → n → ℝ} {m n' : W → ℝ}
    (hm : ∀ t, 1/2 ≤ m t) (hn : ∀ t, 1/2 ≤ n' t) (he : ∀ t, |m t - n' t| ≤ d)
    (hy : Major (fun t i => n' t * Y t i) (a * u))
    (hx : Major (fun t i => m t * X t i - n' t * Y t i) (d * u)) :
    Major Y (2 * a * u) ∧ Major (fun t i => X t i - Y t i) (8 * d * a * u) := by
  have hr {m : ℝ} (h : 1/2 ≤ m) : |m⁻¹| ≤ 2 := by
    have hp : 0 < m := by linarith
    rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith
  have h₁ : Major Y (2 * a * u) := by
    have h := hy.mul (f := fun t => (n' t)⁻¹) zero_le_two fun t => hr (hn t)
    rw [← mul_assoc] at h
    convert h using 3 with t i
    rw [inv_mul_cancel_left₀ (show n' t ≠ 0 by linarith [hn t])]
  refine ⟨h₁,?_⟩
  have h₂ := h₁.mul (f := fun t => n' t - m t) hd fun t => by rw [abs_sub_comm]; exact he t
  have h₃ : d * u ≤ d * (2 * a * u) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu (by linarith)) hd
  have h := ((hx.mono h₃).add h₂).mul (f := fun t => (m t)⁻¹) zero_le_two fun t => hr (hm t)
  rw [show 2 * (2 * (d * (2 * a * u))) = 8 * d * a * u by ring] at h
  convert h using 3 with t i
  have h₄ : 0 < m t := by linarith [hm t]
  field_simp
  ring

/-- A small simultaneous bound for increments of the unnormalized low moments
implies the same for the correction. -/
theorem shift_of_low (E₀ : (Ω → ℝ) → ℝ) (M : Fin r → V → Prop) (ha : 1 ≤ a) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hs : 100000 * d * a^4 ≤ (r:ℝ)⁻¹ ^ 3)
    {X Y : W → (Ω → ℝ) → ℝ} {m n : W → ℝ}
    (hx : ∀ t, LinearOn (X t) Q ∧ X t (fun _ => 1) = 1)
    (hy : ∀ t, LinearOn (Y t) Q ∧ Y t (fun _ => 1) = 1)
    (hm : ∀ t, 1/2 ≤ m t) (hn : ∀ t, 1/2 ≤ n t) (he : ∀ t, |m t - n t| ≤ d)
    (h : ∀ D : Finset (Fin r), D.Nonempty → #D ≤ 3 →
      Major (fun t x => n t * relative E₀ (Y t) Q M D x) (a * factor e u D) ∧
      Major (fun t x => m t * relative E₀ (X t) Q M D x - n t * relative E₀ (Y t) Q M D x)
        (d * factor e u D)) : Shift Q M e u X Y := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (Nat.zero_le e.val).trans_lt e.isLt
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hr' : (r:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hsmall : 8*d*a ≤ 1 :=
    calc
      _ ≤ 100000*d*a^4 := by gcongr <;> norm_num; exact le_self_pow₀ ha (by decide)
      _ ≤ _ := hs.trans (pow_le_one₀ (by positivity) hr')
  intro B hB hc
  have h₁ (C : Finset (Fin r)) (hC : C ⊆ B) (hC' : C.Nonempty) :=
    major_ratio ha hd (factor_nonneg e hu C)
      (X := fun t => relative E₀ (X t) Q M C) (Y := fun t => relative E₀ (Y t) Q M C) hm hn he
      (h C hC' ((card_le_card hC).trans hc)).1 (h C hC' ((card_le_card hC).trans hc)).2
  have h₂ := Major.log_sub (X := fun t => relative E₀ (X t) Q M)
    (Y := fun t => relative E₀ (Y t) Q M) (e := e) (a := 2*a) (by linarith) (by positivity)
    hsmall hu hc (fun C he hn => (h₁ C he hn).1) (fun C he hn => (h₁ C he hn).2)
  have h₃ : 1296 * (8*d*a) * (2*a)^3 ≤ (r:ℝ)⁻¹ ^ #B := by
    refine le_trans ?_ (hs.trans (pow_le_pow_of_le_one (by positivity) hr' hc))
    nlinarith [show 0 ≤ d * a^4 by positivity]
  have h₄ := h₂.mono (mul_le_mul_of_nonneg_right h₃ (factor_nonneg e hu B))
  rw [mul_comm _ (factor e u B)] at h₄
  convert h₄ using 3 with t x
  rw [relative_log M E₀ (hx t).1 (hx t).2 hB,relative_log M E₀ (hy t).1 (hy t).2 hB]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
