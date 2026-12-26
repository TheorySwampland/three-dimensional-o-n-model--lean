module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish.Change

/-! A signed estimate on refinements of the clipped ordinary moments controls the full product of cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish

open Finset

open MeasureTheory

variable {ι : Type} [DecidableEq ι] {A B : Finset (Finset ι)} {D : Finset ι}

open Cumulant (Tame Mom Size clip mean_prod)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : ι → Ω → ℝ} {H : ι → ℝ} {d k : ℕ} {τ : ℝ}

open Cumulant (cum)
variable {𝒰 : Type} [Fintype 𝒰] {F : 𝒰 → ι → Ω → ℝ} {w : 𝒰 → ℝ}
  {b X : ℝ} {m : ℕ}

def fee (d m k : ℕ) (τ b X : ℝ) := ((d:ℝ)^2 * τ)^m * (X + b * (m * tail k))

theorem fee_nonneg (d m k : ℕ) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hx : 0 ≤ X) :
    0 ≤ fee d m k τ b X := by
  have := tail_pos k
  unfold fee
  positivity

theorem fee_mono (hd : 2 ≤ d) (ht : 1 ≤ τ) (hb : 0 ≤ b) (hx : 0 ≤ X)
    {n : ℕ} (hm : n ≤ m) : fee d n k τ b X ≤ fee d m k τ b X := by
  have ht' := tail_pos k
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hd') ht
  exact mul_le_mul (pow_le_pow_right₀ hh hm)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 hm) ht'.le) hb)) (by positivity) (by positivity)

theorem estimate (h : ∀ u, Regular μ (F u) H (active A)) (ha : Pieces A)
    (hd : 2 ≤ d) (hc : #(active A) ≤ m) (hm : m ≤ d)
    (hτ : (1 + (k:ℝ)) * d * 3 ≤ τ)
    (hw : (∑ u, |w u|) ≤ b) (hx : 0 ≤ X)
    (hclip : ∀ B, Pieces B → active B = active A →
      |∑ u, w u * ∏ C ∈ B, moment μ (bounded τ H (F u)) C| ≤
        X * ∏ i ∈ active A, τ * H i) (hH : ∀ i ∈ active A, 0 < H i) :
    |∑ u, w u * ∏ C ∈ A, cum μ (F u) C| ≤ fee d m k τ b X * ∏ i ∈ active A, H i := by
  let n := #(active A)
  have ht := tail_pos k
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hτ' : (d:ℝ) ≤ τ := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hτ
  have hb : 0 ≤ b := le_trans (sum_nonneg fun _ _ => abs_nonneg _) hw
  have hp : 0 ≤ ∏ i ∈ active A, H i := (prod_pos hH).le
  have htH : 0 ≤ ∏ i ∈ active A, τ * H i :=
    prod_nonneg fun i hi => mul_nonneg (by linarith) (hH i hi).le
  let L := (X + b * (n * tail k)) * ∏ i ∈ active A, τ * H i
  have hL : 0 ≤ L := mul_nonneg (by positivity) htH
  refine (expand hL ha (hc.trans hm) ?_).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (fee_mono hd (by linarith) hb hx hc) hp))
  · intro B hB he
    have hh : ∀ u, Regular μ (F u) H (active B) := by rw [he]; exact h
    have he' := total_change (w := w) hh hB hd (by rw [he]; exact hc.trans hm) hτ
    rw [he] at he'
    have he'' : ∏ i ∈ active A, d * H i ≤ ∏ i ∈ active A, τ * H i :=
      prod_le_prod₀ (fun i hi => mul_nonneg (Nat.cast_nonneg _) (hH i hi).le)
        fun i hi => mul_le_mul_of_nonneg_right hτ' (hH i hi).le
    unfold L
    rw [add_mul, mul_assoc b]
    have h₁ := (abs_sub_abs_le_abs_sub _ _).trans he'
    have h₂ := h₁.trans (mul_le_mul hw
      (mul_le_mul_of_nonneg_left he'' (show 0 ≤ n * tail k by positivity))
      (mul_nonneg (by positivity) (prod_nonneg fun i hi =>
        mul_nonneg (Nat.cast_nonneg _) (hH i hi).le)) hb)
    linarith only [h₂, hclip B hB he]
  · unfold L fee n
    rw [prod_mul_distrib, prod_const, mul_pow, pow_mul]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Finish
end
