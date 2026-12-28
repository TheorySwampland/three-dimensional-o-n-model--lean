module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # From antipodal and near-gap bounds to a uniform small fraction -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

namespace Convex

/-- The diagonal pairing on the interior of a period. Endpoints at
the same parity have an integral midpoint. -/
structure Diagonal (L : ℕ) (f : ℕ → ℝ) : Prop where
  pos : ∀ d, 2 ≤ d → d ≤ L → 0 ≤ f d
  mid : ∀ p d q, 2 ≤ p → p ≤ d → d ≤ q → q ≤ L → 2*d = p+q →
    (f d)^2 ≤ f p * f q

variable {f : ℕ → ℝ} {a d L : ℕ} {M : ℝ}

/-- One endpoint can always be used in the reflection at a maximizer. -/
theorem Diagonal.bound (h : Diagonal L f) (ha : 2 ≤ a) (had : a ≤ d) (hd : d ≤ L)
    (hl : f a ≤ M) (hr : f L ≤ M) : f d ≤ M := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc a L) f
    ⟨d,Finset.mem_Icc.mpr ⟨had,hd⟩⟩
  have h₁ := Finset.mem_Icc.mp hm
  refine (hmax d (Finset.mem_Icc.mpr ⟨had,hd⟩)).trans ?_
  have hm₀ := h.pos m (by omega) (by omega)
  rcases hm₀.eq_or_lt with h₀ | h₀
  · exact h₀.symm.trans_le ((h.pos a ha (by omega)).trans hl)
  apply le_of_mul_le_mul_right _ h₀
  rw [← sq]
  by_cases hle : 2*m ≤ a+L
  · refine (h.mid a m (2*m-a) ha (by omega) (by omega) (by omega) (by omega)).trans ?_
    exact mul_le_mul hl (hmax _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
      (h.pos _ (by omega) (by omega)) ((h.pos a ha (by omega)).trans hl)
  · refine (h.mid (2*m-L) m L (by omega) (by omega) (by omega) le_rfl (by omega)).trans ?_
    rw [mul_comm (f _)]
    exact mul_le_mul hr (hmax _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
      (h.pos _ (by omega) (by omega)) ((h.pos L (by omega) le_rfl).trans hr)

/-- At most a fixed number of reflections suffice if the distance
from the first observation is a fixed fraction of the half-period. -/
theorem by_steps {C : ℝ} (hC : 0 < C) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (L a d : ℕ) (A : ℝ), A₀ ≤ A →
      2 ≤ a → a ≤ d → d ≤ L → L-a ≤ 2^m*(d-a) →
      ∀ f, Diagonal L f → f a ≤ C*A^2 → f L ≤ C → f d ≤ ε*A^2 := by
  induction m generalizing ε with
  | zero =>
    refine ⟨max 1 (C/ε),le_max_left _ _,?_⟩
    intro L a d A hA _ had hd hi f _ _ hr
    rw [pow_zero,one_mul] at hi
    rw [show d = L by omega]
    have h₁ := (max_le_iff.mp hA)
    exact hr.trans ((div_le_iff₀' hε).mp
      (h₁.2.trans (le_self_pow₀ h₁.1 (by decide : 2 ≠ 0))))
  | succ m ih =>
    obtain ⟨A₀,h₀,hstep⟩ := ih (ε := ε^2/C) (by positivity)
    refine ⟨A₀,h₀,?_⟩
    intro L a d A hA ha had hd hi f h hl hr
    let r := min L (2*d-a)
    have hrl : d ≤ r := by unfold r; omega
    have hru : r ≤ L := min_le_left _ _
    have hmid : L-a ≤ 2^m*(r-a) := by
      rcases le_total L (2*d-a) with hu | hu
      · rw [show r = L from min_eq_left hu]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      rw [show r = 2*d-a from min_eq_right hu, show 2*d-a-a = 2*(d-a) by omega,
        ← Nat.mul_assoc, ← pow_succ]
      exact hi
    have hright := hstep L a r A hA ha (by omega) hru hmid f h hl hr
    have hr' := hr.trans (le_mul_of_one_le_right hC.le
      (one_le_pow₀ (h₀.trans hA) (n:=2)))
    have hleft : f (2*d-r) ≤ C*A^2 :=
      h.bound ha (by unfold r; omega) (by omega) hl hr'
    apply le_of_sq_le_sq _ (by positivity)
    refine (h.mid (2*d-r) d r (by unfold r; omega) (by omega) hrl hru
      (by unfold r; omega)).trans ?_
    refine (mul_le_mul hleft hright (h.pos r (by omega) hru) (by positivity)).trans_eq ?_
    field_simp

theorem threshold {δ C ε : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (L a d : ℕ) (A : ℝ), A₀ ≤ A →
      2 ≤ a → δ*L ≤ a → 2*a ≤ d → d ≤ L →
      ∀ f, Diagonal L f → f a ≤ C*A^2 → f L ≤ C → f d ≤ ε*A^2 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt δ⁻¹ (by norm_num : (1:ℝ) < 2)
  obtain ⟨A₀,h₀,h⟩ := by_steps hC m hε
  refine ⟨A₀,zero_lt_one.trans_le h₀,?_⟩
  intro L a d A hA ha hδa had hd
  have h₁ : (L:ℝ) ≤ (2:ℝ)^m * a := by
    calc
      (L:ℝ) = δ⁻¹*(δ*L) := (inv_mul_cancel_left₀ hδ.ne' _).symm
      _ ≤ δ⁻¹*a := mul_le_mul_of_nonneg_left hδa (inv_nonneg.mpr hδ.le)
      _ ≤ (2:ℝ)^m*a := mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _)
  have h₂ : L ≤ 2^m*a := by exact_mod_cast h₁
  exact h L a d A hA ha (by omega) hd
    ((Nat.sub_le _ _).trans (h₂.trans (Nat.mul_le_mul_left _ (by omega))))

end Convex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
