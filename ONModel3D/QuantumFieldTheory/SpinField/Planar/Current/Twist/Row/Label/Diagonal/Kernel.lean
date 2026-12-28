module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Finite

/-! Transport through a directed background. The final endpoint may
have any radius. Its amplitude is restored after the weighted visit
estimate, so no positivity of that endpoint is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E]
    (G : Graph I E) (q : I → ℝ) (p : Charge I)

abbrev kernel := Switch.background G (G.weaken q) p

theorem kernel_nonneg (i j : I) : 0 ≤ kernel G q p i j :=
  Switch.background_nonneg G (G.weaken_nonneg q) p i j

theorem reciprocal (hp : 0 < fourier G.charge (G.weaken q) p)
    {i j : I} (hi : q i = 1) (hj : q j = 1) :
    response G q i j ^ 2 ≤ kernel G q p i j * kernel G q p j i := by
  have ht := fourier_pair_le G.charge (G.weaken_nonneg q) (evaluation i / evaluation j) p
  have h₁ : evaluation i / evaluation j * p = p * evaluation i / evaluation j := by
    rw [mul_comm, mul_div_assoc]
  have h₂ : p / (evaluation i / evaluation j) = p * evaluation j / evaluation i := by
    rw [div_eq_mul_inv, inv_div, mul_div_assoc]
  rw [h₁, h₂] at ht
  rw [response, hi, hj, Real.sqrt_one, one_mul, one_mul, kernel,
    Switch.background, Switch.background, div_mul_div_comm, ← sq, le_div_iff₀ (pow_pos hp 2)]
  exact ht

variable [DecidableEq I]

theorem transport (hp : 0 < fourier G.charge (G.weaken q) p)
    (s : Finset α) (P : α → I) (hinj : Set.InjOn P s) (i j : I)
    {m M T : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hlo : ∀ a ∈ s, m ≤ kernel G q p i (P a))
    (hhi : ∀ b ∈ s, (∑ a ∈ s, kernel G q p (P a) (P b)) ≤ M)
    (F : I → ℝ) (hi : T * kernel G q p i j = F i)
    (hf : ∀ a ∈ s, T * kernel G q p (P a) j = F (P a)) :
    m * (∑ a ∈ s, F (P a)) ≤ 4 * M * F i := by
  have hl (x) (hx : x ∈ s.image P) : m ≤ kernel G q p i x := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact hlo a ha
  have hu (y) (hy : y ∈ s.image P) : (∑ x ∈ s.image P, kernel G q p x y) ≤ M := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.sum_image hinj]
    exact hhi b hb
  have h := (NonGaussian.Bridge.Window.finite_weighted G (G.weaken_nonneg q) p hp i j).cancel
    (kernel_nonneg G q p) _ hm hM hl hu
  rw [Finset.sum_image hinj] at h
  rw [← hi, ← Finset.sum_congr rfl hf, ← Finset.mul_sum, mul_left_comm m, mul_left_comm (4*M)]
  exact mul_le_mul_of_nonneg_left h hT

/-- The first ordinary comparison uses the trivial background. -/
theorem mean (s : Finset α) (P : α → I) (hinj : Set.InjOn P s)
    (hfull : ∀ a ∈ s, q (P a) = 1) (i y : I) (hi : q i = 1)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ a ∈ s, m ≤ response G q i (P a))
    (hhi : ∀ b ∈ s, (∑ a ∈ s, response G q (P a) (P b)) ≤ M) :
    m * (∑ a ∈ s, response G q y (P a)) ≤ 4 * M * response G q y i := by
  have he (x : I) (hx : q x = 1) (z : I) (hz : q z = 1) :
      kernel G q 1 x z = response G q x z := by
    rw [kernel, Switch.background_one, response, hx, hz, Real.sqrt_one, one_mul, one_mul]
  have hf (x : I) (hx : q x = 1) :
      Real.sqrt (q y) * kernel G q 1 x y = response G q y x := by
    rw [response_comm, kernel, Switch.background_one, response, hx, Real.sqrt_one, one_mul]
  refine transport G q 1 (by rw [fourier_one]; exact one_pos) s P hinj i y hm hM
    (Real.sqrt_nonneg _) ?_ ?_ (response G q y) (hf i hi) (fun a ha => hf _ (hfull a ha))
  · exact fun a ha => (hlo a ha).trans_eq (he i hi _ (hfull a ha)).symm
  · exact fun b hb => (Finset.sum_congr rfl fun a ha =>
      he _ (hfull a ha) _ (hfull b hb)).trans_le (hhi b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
