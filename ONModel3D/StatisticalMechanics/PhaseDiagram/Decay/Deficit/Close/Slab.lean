module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source
public import Mathlib.Data.Fin.VecNotation

/-! The number of sites of a slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {s w s' w' : ℝ} {R : ℕ}

theorem mem_slab {x : Site} : x ∈ slab s w R ↔ (∀ k, -(R:ℤ) ≤ x k ∧ x k ≤ R) ∧
    0 < x 0 ∧ (x 0 : ℝ) ≤ w * R ∧ |(x 1 : ℝ)| ≤ s * R ∧ |(x 2 : ℝ)| ≤ s * R := by
  rw [slab,mem_filter,mem_Icc,Pi.le_def,Pi.le_def,← forall_and]

theorem slab_mono (hs : s ≤ s') (hw : w ≤ w') : slab s w R ⊆ slab s' w' R := fun x hx => by
  obtain ⟨h,h0,h1,h2,h3⟩ := mem_slab.mp hx
  have hR : (0:ℝ) ≤ R := R.cast_nonneg
  have k1 := mul_le_mul_of_nonneg_right hs hR
  have k2 := mul_le_mul_of_nonneg_right hw hR
  exact mem_slab.mpr ⟨h,h0,h1.trans k2,h2.trans k1,h3.trans k1⟩

theorem card_slab (hs : 0 < s) (hs' : s ≤ 1) (hw' : w ≤ 1) (hR : 1 ≤ w * R) :
    w * s^2 / 2 * (R:ℝ)^3 ≤ #(slab s w R) := by
  have hR' : (0:ℝ) ≤ R := R.cast_nonneg
  let a := ⌊w * R⌋₊
  let b := ⌊s * R⌋₊ + 1
  have ha : (a:ℝ) ≤ w * R := Nat.floor_le (by linarith)
  have hb : ((⌊s * R⌋₊ : ℕ) : ℝ) ≤ s * R := Nat.floor_le (by positivity)
  have ha₁ : 1 ≤ a := Nat.le_floor (by simpa using hR)
  have ha' : w * R / 2 ≤ a := by
    have h1 : w * R < a + 1 := Nat.lt_floor_add_one _
    have h2 : (1:ℝ) ≤ a := by exact_mod_cast ha₁
    linarith
  have hb' : s * R ≤ b := by
    push_cast [b]
    exact (Nat.lt_floor_add_one _).le
  have hc : a * (b * b) ≤ #(slab s w R) := by
    rw [← card_range a,← card_range b,← card_product,← card_product]
    refine card_le_card_of_injOn (fun p => ![(p.1:ℤ) + 1,(p.2.1:ℤ),(p.2.2:ℤ)])
      (fun p hp => ?_) fun p _ p' _ he => ?_
    · simp only [coe_product,Set.mem_prod,mem_coe,mem_range] at hp
      obtain ⟨h0,h1,h2⟩ := hp
      have k0 : ((p.1:ℝ) + 1) ≤ a := by exact_mod_cast h0
      have k1 : (p.2.1:ℝ) ≤ ⌊s * R⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp h1
      have k2 : (p.2.2:ℝ) ≤ ⌊s * R⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp h2
      have r1 : w * R ≤ R := mul_le_of_le_one_left hR' hw'
      have r2 : s * R ≤ R := mul_le_of_le_one_left hR' hs'
      have l0 : (p.1:ℤ) + 1 ≤ R := by exact_mod_cast (k0.trans ha).trans r1
      have l1 : (p.2.1:ℤ) ≤ R := by exact_mod_cast (k1.trans hb).trans r2
      have l2 : (p.2.2:ℤ) ≤ R := by exact_mod_cast (k2.trans hb).trans r2
      refine mem_coe.mpr (mem_slab.mpr ⟨fun k => ?_,?_,?_,?_,?_⟩)
      · fin_cases k <;> constructor <;> simp <;> omega
      · simp only [Matrix.cons_val_zero]
        omega
      · simp only [Matrix.cons_val_zero]
        push_cast
        exact k0.trans ha
      · simp only [Matrix.cons_val_one,Matrix.cons_val_zero,Int.cast_natCast,Nat.abs_cast]
        exact k1.trans hb
      · simp only [Matrix.cons_val,Int.cast_natCast,Nat.abs_cast]
        exact k2.trans hb
    · have e0 := congrFun he 0
      have e1 := congrFun he 1
      have e2 := congrFun he 2
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at e0 e1 e2
      ext <;> omega
  have h1 : ((a * (b * b) : ℕ) : ℝ) ≤ #(slab s w R) := by exact_mod_cast hc
  refine le_trans ?_ h1
  push_cast
  have h2 : (s * R) * (s * R) ≤ (b:ℝ) * b := mul_self_le_mul_self (by positivity) hb'
  have h3 := mul_le_mul ha' h2 (by positivity) a.cast_nonneg
  refine le_trans (le_of_eq ?_) h3
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
