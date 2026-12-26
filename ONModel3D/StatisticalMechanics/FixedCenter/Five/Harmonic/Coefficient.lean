module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Reading
import Mathlib.Tactic.LinearCombination

/-! Extracting one copy of each doubled label in centerstep/repeat.md (1).
The two first order factors have equal arguments. Their middle coefficient
controls the infimum of the quadratic divided by its argument, by Rayleigh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open LeeYang (Axis causal)
open LayerBridge.Capacity (exchange)
open PhaseDiagram.Decay.Product (sheared sheared_causal admits_exchange)
open PhaseDiagram.Decay.Duration.Stable (sheared_cons sheared_perm)

/-- A capacity lower bound gives a middle-coefficient lower bound, even when
one of the outer coefficients vanishes. -/
theorem extract_middle {a b c A C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hr : c * a ≤ b * b)
    (h : ∀ t : ℝ, 0 < t → t * A ≤ C * (a + 2 * t * b + t ^ 2 * c)) :
    A ≤ 4 * C * b := by
  by_contra! hn
  have hm : 0 ≤ A - 2 * C * b := by linarith only [hn, mul_nonneg hC hb]
  have hd := discrim_le_zero (a := C * c) (b := 2 * C * b - A) (c := C * a) fun t => by
    rcases lt_or_ge 0 t with ht | ht
    · linarith only [h t ht]
    · have h' : 0 ≤ (2 * C * b - A) * t :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hm]) ht
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC hc) (mul_self_nonneg _)) h')
        (mul_nonneg hC ha)
  rw [discrim] at hd
  have hl : 2 * C * b < A - 2 * C * b := by linarith only [hn]
  have hs := mul_self_lt_mul_self (by positivity) hl
  linarith only [hs, hd, mul_le_mul_of_nonneg_left hr (sq_nonneg C)]

variable {I E L : Type*} [Fintype I] [Fintype E] {N : ℕ+}
  {u v : E → I} {J : E → ℝ} {i : Fin N} {d : L → Axis I N → ℝ} {s : L → ℝ}
  {l : List (ℝ × (Axis I N → ℝ))}

/-- The signed table of fixed labels with additional first order factors. -/
def reading (u v : E → I) (J : E → ℝ) (i : Fin N) (d : L → Axis I N → ℝ)
    (s : L → ℝ) (l : List (ℝ × (Axis I N → ℝ))) (K : List L) : ℝ :=
  (K.map s).prod * sheared (exchange u v J) i l (K.map d)

theorem reading_perm {K K' : List L} (h : K.Perm K') :
    reading u v J i d s l K = reading u v J i d s l K' := by
  rw [reading, reading, (h.map s).prod_eq, sheared_perm i _ (h.map d)]

theorem reading_step (a : L) (t : ℝ) (K : List L) :
    reading u v J i d s ((t * s a, d a) :: l) K =
      reading u v J i d s l K + t * reading u v J i d s l (a :: K) := by
  simp only [reading, sheared_cons, List.map_cons, List.prod_cons]
  ring

theorem reading_pair (a : L) (t : ℝ) (K : List L) :
    reading u v J i d s ((t * s a, d a) :: (t * s a, d a) :: l) K =
      reading u v J i d s l K + 2 * t * reading u v J i d s l (a :: K) +
        t ^ 2 * reading u v J i d s l (a :: a :: K) := by
  simp only [reading_step]
  ring

variable [Nonempty I]

theorem reading_rayleigh (hJ : ∀ e, 0 ≤ J e) (hd : ∀ a, d a ∈ causal I i)
    (hl : ∀ p ∈ l, p.2 ∈ causal I i) (a : L) (K : List L) :
    reading u v J i d s l (a :: a :: K) * reading u v J i d s l K ≤
      reading u v J i d s l (a :: K) * reading u v J i d s l (a :: K) := by
  have hk : ∀ p ∈ K.map d, p ∈ causal I i := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact hd x
  have h := sheared_causal (admits_exchange i u v hJ) (hd a) (hd a) hl hk
  simp only [reading, List.map_cons, List.prod_cons]
  linear_combination (s a * (K.map s).prod) ^ 2 * h

/-- Remove the duplicated labels successively. First order factors on the
remaining labels preserve all Rayleigh comparisons. -/
theorem reading_double (hJ : ∀ e, 0 ≤ J e) (hd : ∀ a, d a ∈ causal I i)
    (hl : ∀ p ∈ l, p.2 ∈ causal I i) (hn : ∀ K, 0 ≤ reading u v J i d s l K) (K : List L) :
    √(reading u v J i d s l (K ++ K) * reading u v J i d s l []) ≤
      4 ^ K.length * reading u v J i d s l K := by
  induction K generalizing l with
  | nil =>
    simpa only [List.nil_append, List.length_nil, pow_zero, one_mul] using
      (Real.sqrt_mul_self (hn [])).le
  | cons a K ih =>
    let R := reading u v J i d s l
    rw [List.length_cons, pow_succ']
    refine extract_middle (hn K) (hn (a :: K)) (hn (a :: a :: K)) (by positivity)
      (reading_rayleigh hJ hd hl a K) ?_
    intro t ht
    let m := (t * s a, d a) :: (t * s a, d a) :: l
    have hm : ∀ p ∈ m, p.2 ∈ causal I i :=
      List.forall_mem_cons.mpr ⟨hd a, List.forall_mem_cons.mpr ⟨hd a, hl⟩⟩
    let S := reading u v J i d s m
    have he (A : List L) : S A = R A + 2 * t * R (a :: A) + t ^ 2 * R (a :: a :: A) :=
      reading_pair a t A
    have hR (A : List L) : 0 ≤ R A := hn A
    have hS (A : List L) : 0 ≤ S A := by
      rw [he]
      exact add_nonneg (add_nonneg (hR _) (mul_nonneg (by positivity) (hR _)))
        (mul_nonneg (sq_nonneg _) (hR _))
    rw [← reading_pair]
    refine le_trans ?_ (ih hm hS)
    have he' : R ((a :: K) ++ (a :: K)) = R (a :: a :: (K ++ K)) :=
      reading_perm (List.perm_middle.cons _)
    have h₁ : t ^ 2 * R ((a :: K) ++ (a :: K)) ≤ S (K ++ K) := by
      rw [he', he]
      exact le_add_of_nonneg_left (add_nonneg (hR _) (mul_nonneg (by positivity) (hR _)))
    have h₂ : R [] ≤ S [] := by
      rw [he]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hR _)))
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hR _)))
    conv_lhs => rw [← Real.sqrt_sq ht.le, ← Real.sqrt_mul (sq_nonneg t), ← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (hR _) (hS _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
