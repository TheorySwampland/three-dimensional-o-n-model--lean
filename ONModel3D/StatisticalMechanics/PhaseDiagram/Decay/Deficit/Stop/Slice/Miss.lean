module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Ahead

/-! Every active row not covered by the derivative estimate belongs to a screened group,
including all rows of the top order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

variable {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

theorem far (hA : 0 ≤ A) (hL : 1 ≤ L) (hr : 0 < r)
    {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : (R:ℝ) < ((y.toNat - x.toNat : ℕ):ℝ) * Shape.load A L r) :
    (x:ℝ) + (R:ℝ) * (r:ℝ)^(-(A+1)) / 2 ≤ y := by
  have h₁ : ((y.toNat - x.toNat : ℕ):ℝ) = y - (x:ℝ) := by
    rw [Nat.cast_sub (by omega),← Int.cast_natCast y.toNat,Int.toNat_of_nonneg (hx.trans hxy),
      ← Int.cast_natCast x.toNat,Int.toNat_of_nonneg hx]
  have h₂ := h.trans_le (mul_le_mul_of_nonneg_left (Shape.load_le hA hL r) (Nat.cast_nonneg _))
  rw [h₁] at h₂
  have h₃ := (div_lt_iff₀ (by positivity : 0 < (r:ℝ)^(A+1))).mpr h₂
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv]
  have h₄ : (x:ℝ) ≤ y := by exact_mod_cast hxy
  linarith

theorem missed (hA : 0 ≤ A) (hL : 1 ≤ L) (hJ : L ≤ J) (ht : J = lastOrder A R)
    (h : Faces P (signal i j _) ν.toMeasure step R Y τ γ c C)
    (hc : Joint.Cover 𝒯 d e) (H : ↥(slab s w R) → ℕ) (hh : ∀ x, H x = (x.val 0).toNat)
    (k : Fin K) (a : Cell J K ↥(slab s w R)) (ha : k.val < a.2.2.val)
    (hw : coef P.site m A L R H v a ≠ 0)
    (hn : ¬(a.1.val + 1 ≤ J ∧ Rising A L R P.site H k a.2.1)) :
    L ≤ a.1.val ∧ ∃ b, 𝒯.order b = a.1.val ∧ 𝒯.start b ≤ k ∧ k ≤ 𝒯.stop b ∧
      Group A R (𝒯.mirror b) a.2.1 := by
  have hm : mass P.site m a.2.1 a.2.2 ≠ 0 := by
    intro he
    exact hw (by simp only [coef,he,mul_zero,Real.sqrt_zero])
  have h₁ := ahead h ha hm
  have h₂ : ∀ z, H (P.site k) ≤ H (a.2.1 z) := fun z => by
    rw [hh,hh]
    exact Int.toNat_le_toNat (h₁ z)
  have hr : a.1.val ≤ J := Nat.le_of_lt_succ a.1.isLt
  by_cases hl : a.1.val < J
  · have h₃ : a.1.val ≠ 0 := fun hz => hn ⟨hl,h₂,Or.inl hz⟩
    have h₄ (z : Fin a.1.val) :
        (R:ℝ) < ((H (a.2.1 z) - H (P.site k):ℕ):ℝ) * Shape.load A L a.1.val :=
      lt_of_not_ge fun hz => hn ⟨hl,h₂,Or.inr ⟨z,hz⟩⟩
    have h₅ : L ≤ a.1.val := by
      by_contra! h'
      have h₆ := h₄ ⟨0,Nat.pos_of_ne_zero h₃⟩
      rw [Shape.load,Icc_eq_empty_of_lt h',sum_empty,mul_zero] at h₆
      exact (Nat.cast_nonneg R).not_gt h₆
    refine ⟨h₅,hc.cover _ h₅ hr k _ fun z => ?_⟩
    have h₆ := h₄ z
    rw [hh,hh] at h₆
    rw [gap,ite_eq_left (hl.trans_eq ht)]
    exact far hA hL (Nat.pos_of_ne_zero h₃) (mem_slab.mp (P.site k).property).2.1.le (h₁ z) h₆
  · have h₃ : a.1.val = J := le_antisymm hr (not_lt.mp hl)
    have h₄ := hJ.trans h₃.ge
    refine ⟨h₄,hc.cover _ h₄ hr k _ fun z => ?_⟩
    rw [gap,ite_eq_right (not_lt.mpr (h₃.trans ht).ge),zero_div,add_zero]
    exact_mod_cast h₁ z

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
