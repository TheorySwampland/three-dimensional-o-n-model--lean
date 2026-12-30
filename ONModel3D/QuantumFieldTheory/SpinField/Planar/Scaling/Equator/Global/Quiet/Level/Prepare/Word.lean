module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Words of readings at increasing angles between zero and half a turn. A
reading at angle zero is a bounded operator, a reading at the last angle is
a bounded element of a second algebra, and a common shift of the angles is an
imaginary time. The norm of the word is at most the product of the bounds.
If the first angle is positive, the word is close to the orbit of the unit
ball of the second algebra, with a power given by this angle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {Ω : H}

/-- Words of readings with bounds c. -/
structure Words {ι : Type*} (U : ℝ → H →ₗᵢ[ℂ] H) (N : VonNeumannAlgebra H) (Ω : H) (c : ι → ℝ)
    (w : List (ℝ × ι) → H) : Prop where
  zero : ∀ x, U 0 x = x
  back : ∀ t v, ∃ v', ‖v'‖ ≤ ‖v‖ ∧ sight N Ω v' ≤ sight N Ω v ∧ ∀ x, ⟪v,U t x⟫_ℂ = ⟪v',x⟫_ℂ
  nonneg : ∀ i, 0 ≤ c i
  empty : w [] = Ω
  lower : ∀ i l, Ordered ((0,i) :: l) → ‖w ((0,i) :: l)‖ ≤ c i * ‖w l‖
  upper : ∀ i l, Ordered (l ++ [(Real.pi,i)]) → ∃ B ∈ N, ‖B‖ ≤ c i ∧ w (l ++ [(Real.pi,i)]) = B (w l)
  reach : ∀ l τ, 0 < τ → Ordered l → Ordered (shift τ l) →
    Reach (fun t => U t) (w l) (w (shift τ l)) τ

namespace Words

variable {ι : Type*} {U : ℝ → H →ₗᵢ[ℂ] H} {c : ι → ℝ} {w : List (ℝ × ι) → H}

private theorem mix {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 1) : a ^ (1-s) * a ^ s = a := by
  rw [← Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hs') hs, sub_add_cancel, Real.rpow_one]

private theorem tail_ordered {l : List (ℝ × ι)} {p : ℝ × ι} (h : Ordered (p :: l)) : Ordered l :=
  ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq),(List.pairwise_cons.mp h.2).2⟩

private theorem init_ordered {l : List (ℝ × ι)} {p : ℝ × ι} (h : Ordered (l ++ [p])) : Ordered l :=
  ⟨fun q hq => h.1 q (List.mem_append_left _ hq),(List.pairwise_append.mp h.2).1⟩

private theorem shift_concat (τ : ℝ) (n : List (ℝ × ι)) (β : ℝ) (k : ι) :
    shift τ (n ++ [(β,k)]) = shift τ n ++ [(β+τ,k)] := by
  rw [shift, List.map_append]
  rfl

private theorem cost_concat (n : List (ℝ × ι)) (β : ℝ) (k : ι) :
    cost c (n ++ [(β,k)]) = c k * cost c n := by
  rw [cost, List.map_append, List.prod_append, mul_comm]
  simp [cost]

/-- The norm of a word is at most the product of the bounds. -/
theorem norm_le (h : Words U N Ω c w) (hΩ : ‖Ω‖ ≤ 1) :
    ∀ (n : ℕ) (l : List (ℝ × ι)), l.length = n → Ordered l → ‖w l‖ ≤ cost c l := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    rw [List.length_eq_zero_iff.mp hl, h.empty]
    simpa [cost] using hΩ
  | succ n ih =>
    rintro (_ | ⟨⟨α,i⟩,m⟩) hlen hl
    · exact absurd hlen (by simp)
    rw [List.length_cons, Nat.succ_inj] at hlen
    obtain ⟨β,k,r,he,hαβ,hβ,h₀,h₁,hr⟩ := exists_ends hl
    have hlow : ‖w (shift (-α) ((α,i) :: m))‖ ≤ cost c ((α,i) :: m) := by
      have hs : shift (-α) ((α,i) :: m) = (0,i) :: shift (-α) m := by
        rw [shift, List.map_cons, add_neg_cancel]
        rfl
      rw [hs] at h₀ ⊢
      refine (h.lower _ _ h₀).trans ?_
      have hi := ih (shift (-α) m) (by rw [shift, List.length_map, hlen]) (tail_ordered h₀)
      rw [cost_shift] at hi
      exact mul_le_mul_of_nonneg_left hi (h.nonneg i)
    rcases (hl.1 _ List.mem_cons_self).1.eq_or_lt with hz | hz
    · obtain rfl : (0:ℝ) = α := hz
      rwa [neg_zero, shift_zero] at hlow
    have hup : ‖w (shift (Real.pi-β) ((α,i) :: m))‖ ≤ cost c ((α,i) :: m) := by
      have hs : shift (Real.pi-β) ((α,i) :: m) = shift (Real.pi-β) r ++ [(Real.pi,k)] := by
        rw [he, shift_concat, add_sub_cancel]
      rw [hs] at h₁ ⊢
      obtain ⟨B,-,hB,hw⟩ := h.upper _ _ h₁
      rw [hw, he, cost_concat]
      refine (B.le_of_opNorm_le hB _).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg k))
      have hi := ih (shift (Real.pi-β) r) (by rw [shift, List.length_map, hr, hlen]) (init_ordered h₁)
      rwa [cost_shift] at hi
    have hα : 0 < α := hz
    have e₁ : shift (Real.pi-β) ((α,i) :: m) =
        shift (Real.pi-β+α) (shift (-α) ((α,i) :: m)) := by
      rw [shift_shift]
      congr 1
      ring
    have e₂ : shift α (shift (-α) ((α,i) :: m)) = (α,i) :: m := by
      rw [shift_shift, neg_add_cancel, shift_zero]
    have hτ : α ≤ Real.pi-β+α := by linarith only [hβ]
    have hu := h.reach _ (Real.pi-β+α) (hα.trans_le hτ) h₀ (by rwa [← e₁])
    have hv := h.reach _ α hα h₀ (by rwa [e₂])
    rw [← e₁] at hu
    rw [e₂] at hv
    refine (Reach.norm_le (h.zero _) hu hv hα hτ hlow hup).trans_eq
      (mix (cost_nonneg h.nonneg _) (by positivity) ((div_le_one (hα.trans_le hτ)).mpr hτ))

private theorem weights {K n m s r : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hr' : r ≤ 1) :
    (n * K) ^ (1-s) * (K * (n ^ (1-r) * m ^ r)) ^ s = K * (n ^ (1-r*s) * m ^ (r*s)) := by
  have h₁ : (0:ℝ) ≤ 1-s := sub_nonneg.mpr hs'
  have h₂ : (0:ℝ) ≤ 1-r := sub_nonneg.mpr hr'
  rw [Real.mul_rpow hn hK, Real.mul_rpow hK (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn, ← Real.rpow_mul hm,
    show n ^ (1-r*s) = n ^ (1-s) * n ^ ((1-r)*s) by
      rw [← Real.rpow_add_of_nonneg hn h₁ (by positivity)]
      congr 1
      ring]
  conv_rhs => rw [← mix hK hs hs']
  ring

/-- A word whose first angle is positive is read by v mostly through the
unit ball of the second algebra. -/
theorem inner_le (h : Words U N Ω c w) (hΩ : ‖Ω‖ ≤ 1) :
    ∀ (n : ℕ) (α : ℝ) (i : ι) (m : List (ℝ × ι)), m.length = n → Ordered ((α,i) :: m) → ∀ v,
      ‖⟪v,w ((α,i) :: m)⟫_ℂ‖ ≤
        cost c ((α,i) :: m) * (‖v‖ ^ (1 - α/Real.pi) * sight N Ω v ^ (α/Real.pi)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α i m hlen hl v
    obtain ⟨β,k,r,he,hαβ,hβ,h₀,h₁,hr⟩ := exists_ends hl
    have hnorm {l : List (ℝ × ι)} (hl : Ordered l) : ‖w l‖ ≤ cost c l := h.norm_le hΩ _ l rfl hl
    rcases (hl.1 _ List.mem_cons_self).1.eq_or_lt with hz | hz
    · obtain rfl : (0:ℝ) = α := hz
      rw [zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnorm hl) (norm_nonneg v))
    have hα : 0 < α := hz
    have hτ : α ≤ Real.pi-β+α := by linarith only [hβ]
    have hτ' : 0 < Real.pi-β+α := hα.trans_le hτ
    have hτπ : Real.pi-β+α ≤ Real.pi := by linarith only [hαβ]
    have e₁ : shift (Real.pi-β) ((α,i) :: m) =
        shift (Real.pi-β+α) (shift (-α) ((α,i) :: m)) := by
      rw [shift_shift]
      congr 1
      ring
    have e₂ : shift α (shift (-α) ((α,i) :: m)) = (α,i) :: m := by
      rw [shift_shift, neg_add_cancel, shift_zero]
    have hlow (v : H) : ‖⟪v,w (shift (-α) ((α,i) :: m))⟫_ℂ‖ ≤ ‖v‖ * cost c ((α,i) :: m) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
      exact (hnorm h₀).trans_eq (cost_shift _ _ _)
    have hup (v : H) : ‖⟪v,w (shift (Real.pi-β) ((α,i) :: m))⟫_ℂ‖ ≤ cost c ((α,i) :: m) *
        (‖v‖ ^ (1 - (Real.pi-β+α)/Real.pi) * sight N Ω v ^ ((Real.pi-β+α)/Real.pi)) := by
      have hs : shift (Real.pi-β) ((α,i) :: m) = shift (Real.pi-β) r ++ [(Real.pi,k)] := by
        rw [he, shift_concat, add_sub_cancel]
      rw [hs] at h₁ ⊢
      obtain ⟨B,hBN,hB,hw⟩ := h.upper _ _ h₁
      have hin (x : H) : ⟪v,B x⟫_ℂ = ⟪star B v,x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hw]
      rcases r with _ | ⟨⟨α₂,i₂⟩,r⟩
      · obtain ⟨hp,-⟩ := List.cons_eq_cons.mp (he.trans (List.nil_append _))
        have hαβ' : α = β := congrArg Prod.fst hp
        rw [show w (shift (Real.pi-β) []) = Ω from h.empty, he, cost_concat, hαβ', sub_add_cancel,
          div_self Real.pi_ne_zero, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
        simpa [cost] using le_sight hBN hB
      · obtain ⟨hp,-⟩ := List.cons_eq_cons.mp (he.trans (List.cons_append ..))
        have hα' : α₂ + (Real.pi-β) = Real.pi-β+α := by
          rw [show α₂ = α from (congrArg Prod.fst hp).symm, add_comm]
        have hsr : shift (Real.pi-β) ((α₂,i₂) :: r) = (Real.pi-β+α,i₂) :: shift (Real.pi-β) r := by
          rw [← hα']
          rfl
        have hi := init_ordered h₁
        have hcr : cost c ((Real.pi-β+α,i₂) :: shift (Real.pi-β) r) = cost c ((α₂,i₂) :: r) := by
          rw [← hsr, cost_shift]
        rw [hsr] at hi ⊢
        rw [List.length_cons] at hr
        have hk := ih r.length (by omega) _ i₂ (shift (Real.pi-β) r) (by rw [shift, List.length_map]) hi
          (star B v)
        rw [hin, he, cost_concat]
        rw [hcr] at hk
        refine hk.trans ?_
        have hr₀ : 0 ≤ 1 - (Real.pi-β+α)/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hτπ)
        have hr₁ : 0 ≤ (Real.pi-β+α)/Real.pi := div_nonneg hτ'.le Real.pi_pos.le
        have hBv : ‖star B v‖ ≤ c k * ‖v‖ :=
          (star B).le_of_opNorm_le ((norm_star B).trans_le hB) v
        have hs := sight_nonneg N Ω v
        rw [mul_comm (c k), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (cost_nonneg h.nonneg _)
        refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hBv hr₀)
          (Real.rpow_le_rpow (sight_nonneg _ _ _) (sight_star hBN hB) hr₁)
          (Real.rpow_nonneg (sight_nonneg _ _ _) _)
          (Real.rpow_nonneg (mul_nonneg (h.nonneg k) (norm_nonneg v)) _)).trans_eq ?_
        rw [Real.mul_rpow (h.nonneg k) (norm_nonneg v), Real.mul_rpow (h.nonneg k) hs]
        conv_rhs => rw [← mix (h.nonneg k) hr₁ ((div_le_one Real.pi_pos).mpr hτπ)]
        ring
    have hu := h.reach _ (Real.pi-β+α) hτ' h₀ (by rwa [← e₁])
    have hv := h.reach _ α hα h₀ (by rwa [e₂])
    rw [← e₁] at hu
    rw [e₂] at hv
    have hs := sight_nonneg N Ω v
    have hc := cost_nonneg h.nonneg ((α,i) :: m)
    have hr₀ : 0 ≤ 1 - (Real.pi-β+α)/Real.pi := sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr hτπ)
    have hr₁ : 0 ≤ (Real.pi-β+α)/Real.pi := div_nonneg hτ'.le Real.pi_pos.le
    refine (Reach.interpolate (innerSL ℂ v) (h.zero _) hu hv hα hτ
      (a := ‖v‖ * cost c ((α,i) :: m)) (b := cost c ((α,i) :: m) *
        (‖v‖ ^ (1 - (Real.pi-β+α)/Real.pi) * sight N Ω v ^ ((Real.pi-β+α)/Real.pi)))
      (fun t => ?_) fun t => ?_).trans_eq ?_
    · obtain ⟨v',h₁',h₂',h₃'⟩ := h.back t v
      rw [innerSL_apply_apply, h₃']
      exact (hlow v').trans (mul_le_mul_of_nonneg_right h₁' hc)
    · obtain ⟨v',h₁',h₂',h₃'⟩ := h.back t v
      rw [innerSL_apply_apply, h₃']
      refine (hup v').trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h₁' hr₀)
        (Real.rpow_le_rpow (sight_nonneg _ _ _) h₂' hr₁) (Real.rpow_nonneg (sight_nonneg _ _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [weights hc (norm_nonneg v) hs (div_nonneg hα.le hτ'.le) ((div_le_one hτ').mpr hτ)
        ((div_le_one Real.pi_pos).mpr hτπ), show (Real.pi-β+α)/Real.pi * (α/(Real.pi-β+α)) = α/Real.pi by
          field_simp]

end Words
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
