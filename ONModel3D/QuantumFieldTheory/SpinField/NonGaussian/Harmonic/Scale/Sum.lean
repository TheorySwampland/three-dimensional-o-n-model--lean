module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Result
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Ordered gaps cost one harmonic sum on each side of a chosen insertion. The estimate applies to arbitrary finite index sets without an ordering instance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale

open Filter MeasureTheory Threshold
open Qualification (amplitude amplitude_pos)
open Long.Profile (gain Selected Bounds)
variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x : ι → Site} {R r i j v : ℕ} {t δ ε C ρ γ η : ℝ}

def height (n : ℕ) : ℝ := 1 + Real.log (n+1:ℝ)

theorem height_one (n : ℕ) : 1 ≤ height n :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem height_pos (n : ℕ) : 0 < height n := zero_lt_one.trans_le (height_one _)

theorem inverse_sum (T : Finset ι) (f : ι → ℝ) (ht : 0 < t)
    (hl : ∀ i ∈ T, t ≤ f i) (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → t ≤ |f i - f j|) :
    (∑ i ∈ T, t / f i) ≤ (harmonic T.card:ℝ) ∧
      (T.Nonempty → ∃ i ∈ T, (T.card:ℝ)*t ≤ f i) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i,hi,hm⟩ := T.exists_max_image f hne
    let D := T.erase i
    have hs : D ⊆ T := Finset.erase_subset ..
    obtain ⟨hh,hx⟩ := ih D (Finset.erase_ssubset hi) (fun j hj => hl j (hs hj))
      (fun j hj k hk => hd j (hs hj) k (hs hk))
    have hc : T.card = D.card + 1 := (Finset.card_erase_add_one hi).symm
    have he : (T.card:ℝ)*t ≤ f i := by
      rw [hc,Nat.cast_succ]
      rcases D.eq_empty_or_nonempty with h|h
      · simpa [h] using hl i hi
      obtain ⟨j,hj,hj'⟩ := hx h
      have h₁ := hd j (hs hj) i hi (Finset.mem_erase.mp hj).1
      rw [abs_of_nonpos (sub_nonpos.mpr (hm j (hs hj)))] at h₁
      linarith
    refine ⟨?_,fun _ => ⟨i,hi,he⟩⟩
    rw [← Finset.sum_erase_add T _ hi,hc,harmonic_succ,Rat.cast_add,Rat.cast_inv,
      Rat.cast_natCast]
    refine add_le_add hh ?_
    rw [← one_div,div_le_div_iff₀ (ht.trans_le (hl i hi)) (by positivity),one_mul,mul_comm]
    rwa [hc] at he

theorem one_side [Fintype ι] (T : Finset ι) (f D : ι → ℝ) (ht : 0 < t)
    (hl : ∀ i ∈ T, t ≤ f i) (hu : ∀ i ∈ T, f i ≤ D i)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → t ≤ |f i - f j|) :
    (∑ i ∈ T, t / D i) ≤ height (Fintype.card ι) := by
  have hm : (harmonic T.card:ℝ) ≤ height (Fintype.card ι) := by
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simpa using (height_pos (Fintype.card ι)).le
    refine (harmonic_le_one_add_log _).trans (add_le_add le_rfl
      (Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hne) ?_))
    exact le_trans (by exact_mod_cast (Finset.card_le_univ T))
      (le_add_of_nonneg_right zero_le_one)
  exact (Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left ht.le
    (ht.trans_le (hl i hi)) (hu i hi)).trans ((inverse_sum T f ht hl hd).1.trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale
end
