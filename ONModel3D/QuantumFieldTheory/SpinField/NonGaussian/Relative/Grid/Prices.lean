module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Scale

/-! A per-endpoint hypothesis at large scales and a single-visit
bound at small scales. The incoming function can vanish on a cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open Encounter NearLeg MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : Finset Site} {t o : Site}
  {h : Site → ℝ} {ρ K Z C : ℝ} {m n j i : ℕ}

def block (o : Site) (i : ℕ) := cube o (2^i)

theorem block_card (o : Site) (i : ℕ) :
    ((block o i).card : ℝ) = ((2:ℝ)^i)^3 := by simp [block,cube_card]

structure Prices (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (F : Clock Ω) (μ : Measure Ω) (A : Finset Site) (h : Site → ℝ) (t : Site)
    (m n j : ℕ) (K Z : ℝ) : Prop where
  nn : ∀ x ∈ A, 0 ≤ h x
  single : ∀ x ∈ A, (∫ s, F.w x s ∂μ) ≤ Z * h x
  apart : ∀ i ≥ j, ∀ o, block o (n+(i+1)) ⊆ A → ∃ p : Site → ℝ,
    (∀ x ∈ block o (n+(i+1)), 0 ≤ p x) ∧
    Separated F μ t (block o (n+(i+1))) m (2^i) p ∧
    (∑ x ∈ block o (n+(i+1)), p x) ≤
      K * Z * (width ν ρ (n+(i+1)))^m * ∑ x ∈ block o (n+(i+1)), h x

theorem Prices.base (g : Prices ν ρ F μ A h t m n j K Z)
    (hm : 0 < m) (hA : block o i ⊆ A) :
    F.power μ (block o i) m ≤ (((2:ℝ)^i)^3)^(m-1) * Z * ∑ x ∈ block o i, h x := by
  have hs := Finset.sum_le_sum (s := block o i) fun x hx => g.single x (hA hx)
  rw [← Finset.mul_sum] at hs
  have hu := F.crude μ (block o i) hm
  rw [block_card,Clock.first] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left hs (by positivity))

theorem Prices.step (g : Prices ν ρ F μ A h t m n j K Z)
    (hm : 0 < m) (hi : j ≤ i) (hA : block o (n+(i+1)) ⊆ A)
    (hc : ∀ b, block b (i+1) ⊆ A → F.power μ (block b (i+1)) m ≤
      C * ∑ x ∈ block b (i+1), h x) :
    F.power μ (block o (n+(i+1))) m ≤
      (penalty m * C + 4^m * m * K * Z * scale ν ρ m (n+(i+1))) *
        ∑ x ∈ block o (n+(i+1)), h x := by
  obtain ⟨p,hp,ht,hp'⟩ := g.apart i hi o hA
  have he : block o (n+(i+1)) = cube o (2^n*(2*2^i)) := by rw [block,pow_add,pow_succ']
  have h₁ : 1 ≤ 2^n := Nat.one_le_pow _ _ (by simp)
  have h₂ : 1 ≤ 2^i := Nat.one_le_pow _ _ (by simp)
  rw [he] at hA hp ht hp' ⊢
  refine (Relative.step h₁ h₂ hm hp ht).trans ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by unfold penalty; positivity) |>.trans
    (mul_assoc _ _ _).symm.le) ?_
  · have hg (u : Fin 3 → Fin (2^n)) :
        F.power μ (cell o (2*2^i) u) m ≤ C * ∑ x ∈ cell o (2*2^i) u, h x := by
      have eq : cell o (2*2^i) u = block (child o (2*2^i) u) (i+1) := by
        rw [block,pow_succ']; rfl
      rw [eq]
      exact hc _ (by rw [← eq]; exact (child_cube_subset _ _ _).trans hA)
    have hh := Finset.sum_le_sum (s := Finset.univ) fun u _ => hg u
    rwa [← Finset.mul_sum,partition _ _ (by omega : 1 ≤ 2*2^i)] at hh
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp' (by positivity)) (by positivity)).trans_eq ?_
  rw [← scale_tuple ν ρ _ hm,pow_add (2:ℝ) n,pow_succ' (2:ℝ) i]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
