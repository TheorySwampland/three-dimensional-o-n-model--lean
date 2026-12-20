module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Transfer

/-! Nonuniform form of os/vector/activate.md (5), evaluated at
s = δ h, and its finite-volume consequence (7). The constants may
depend on the number of factors, independently of the signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge (Disc Residual spinProj)

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β h δ C : ℝ}

/-- Upper half of the nonuniform periodic pressure estimate. -/
def HasPressure (β : ℝ) (e : Residual i j) (k : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ {T : Type} [AddCommGroup T] [Fintype T] (q : Site →+ T)
      (A : Finset Site) (p : Fin k → Slot i j) (b : Site → Fin k → Bool),
      Set.InjOn q (A : Set Site) →
      ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → δ ≤ c →
      (∫ σ, batch A p b (δ*h) σ ∂(fieldState β q e.val h).toMeasure) ≤
        Real.exp (δ*h * (∑ a ∈ A, readings (fieldState β q e.val h) (window p (b a))) +
          C * δ^2 * h * A.card)

variable {T : Type} [AddCommGroup T] [Fintype T] {q : Site →+ T}

theorem uniform_gap (e : Fin N) (r : ℕ)
    (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site))
    (A : Finset Site) (p : Fin k → Slot i j) (b : Site → Fin k → Bool)
    (ha : ∀ a ∈ A, ∀ t : Fin k, a + (p t).1 ∈ box (r+1))
    (hh : 0 < h) (hd : 0 < δ) (σ : SpinConfiguration N)
    (hb : (∫ τ, batch A p b (δ*h) τ ∂(fieldState β q e h).toMeasure) ≤
      Real.exp (δ*h * (∑ a ∈ A, readings (fieldState β q e h) (window p (b a))) +
        C * δ^2 * h * A.card)) :
    δ*h * (∑ a ∈ A, gap β (box (r+1)) (fieldState β q e h) p σ a (b a)) +
      h * resample β (box (r+1)) (patch e (box (r+1))) σ ≤
      errorTerm β q e h r + C * δ^2 * h * A.card + A.card * (δ*h * (3/2 : ℝ)^k)^2 := by
  have hs := (mul_pos hd hh).le
  have hj := lower_tiltedBatch (box (r+1)) A e p b β σ hs h
  have hu := (hj.trans (compare_batch β r hi e A p b ha hs hh.le σ)).trans
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp] at hu
  simp only [gap,Finset.sum_sub_distrib]
  linarith only [hu]

theorem uniform_mean (e : Fin N) (r : ℕ)
    (hi : Set.InjOn q (neighborhood (box (r+1)) : Set Site))
    (A : Finset Site) (p : Fin k → Slot i j) (b : Fin k → Bool)
    (ha : ∀ a ∈ A, ∀ t : Fin k, a + (p t).1 ∈ box (r+1))
    (hh : 0 < h) (hh' : h ≤ 1) (hd : 0 < δ)
    (hm : spontaneousMagnetization N β = 0)
    {μ : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ)
    (he : errorTerm β q e h r ≤ δ^2 * h * A.card)
    (hb : ∀ c : Site → Fin k → Bool,
      (∫ τ, batch A p c (δ*h) τ ∂(fieldState β q e h).toMeasure) ≤
        Real.exp (δ*h * (∑ a ∈ A, readings (fieldState β q e h) (window p (c a))) +
          C * δ^2 * h * A.card)) :
    ∑ a ∈ A, localError β (box (r+1)) (window p b)
      (readings (fieldState β q e h) (window p b)) μ a ≤
      A.card * (2^k * (1+C+((3/2 : ℝ)^k)^2) * δ) := by
  apply le_of_mul_le_mul_left _ (mul_pos hd hh)
  refine (mean_abs_le e (box (r+1)) A (fieldState β q e h) p b (mul_pos hd hh).le
    hm ht hg fun σ c => uniform_gap e r hi A p c ha hh hd σ (hb c)).trans ?_
  have hsq : (A.card : ℝ) * (δ*h * (3/2 : ℝ)^k)^2 ≤
      A.card * (δ^2 * h * ((3/2 : ℝ)^k)^2) := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith : h^2 ≤ h) (sq_nonneg _))
        (sq_nonneg _)) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add he (le_refl _)) hsq)
    (by positivity : (0 : ℝ) ≤ 2^k)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
