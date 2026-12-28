module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reflect

/-!
# Growth of a reflected square

The reflected square of an observable at distance D from the first plane is
logarithmically convex in the position of the plane. Hence its growth over
the first n planes is at most the fraction n / D of the plain square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Stress.Fixed Stress.Fixed.Shell
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Slide (Local lower upper pair raw)

variable {G : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {i : Fin 3} {h : ℤ}

theorem pair_midpoint (hr : IsReflectionPositiveState ν.toMeasure) {D : ℤ}
    (hG : Local (upper i D) G) (hm : h + 1 ≤ D) :
    pair ν i h G G ^ 2 ≤ pair ν i (h + 1) G G * pair ν i (h - 1) G G := by
  have hl : Local (lower i (h - 1)) (Slide.flip i h G) :=
    (hG.flip h).mono fun x (hy : x i ≤ 2 * h - D) => show x i ≤ h - 1 by omega
  have hu : Local (upper i (h - 1)) G := hG.mono fun x (hy : D ≤ x i) => show h - 1 ≤ x i by omega
  have hs := Slide.pair_sq_le hr le_rfl hl hu
  rw [Slide.pair_flip hr hG.1, Slide.raw_comm, show 2 * h - (h - 1) = h + 1 by ring] at hs
  exact hs

/-- A convex sequence lies below its chord from the first index. -/
theorem chord {v : ℕ → ℝ} {D : ℕ} (hv : ∀ n, n + 2 ≤ D → 2 * v (n + 1) ≤ v n + v (n + 2))
    {n : ℕ} (hn : n ≤ D) : (D : ℝ) * (v n - v 0) ≤ n * (v D - v 0) := by
  have he (m : ℕ) (hm : m + 1 ≤ D) : v m - v 0 ≤ m * (v (m + 1) - v m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ := ih (by omega)
      have h₂ := mul_le_mul_of_nonneg_left (hv m hm) (Nat.cast_nonneg (α := ℝ) (m + 1))
      push_cast at h₂ ⊢
      linarith only [h₁, h₂]
  rcases n.eq_zero_or_pos with rfl | hp
  · simp
  induction D, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h₁ := ih (fun j hj => hv j (by omega)) fun j hj => he j (by omega)
    have h₂ := he m le_rfl
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (hp.trans_le hm)
    have hc : (n : ℝ) * ((m + 1) * (v m - v 0)) ≤ n * (m * (v (m + 1) - v 0)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₂]) (Nat.cast_nonneg n)
    have hd := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ m + 1)
    refine le_of_mul_le_mul_left ?_ hm'
    push_cast
    linarith only [hc, hd]

theorem growth_bound (hr : IsReflectionPositiveState ν.toMeasure) {n D : ℕ}
    (hG : Local (upper i D) G) (hn : n ≤ D) :
    (D : ℝ) * (pair ν i n G G - pair ν i 0 G G) ≤ n * ∫ σ, G σ ^ 2 ∂ν.toMeasure := by
  have hp (k : ℕ) (hk : k ≤ D) : 0 ≤ pair ν i k G G := hG.nonneg hr (Nat.cast_le.mpr hk)
  have hc := chord (v := fun k : ℕ => pair ν i k G G) (D := D) (fun k hk => by
    have hm := pair_midpoint hr hG (h := (k + 1 : ℕ)) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k + 2 : ℕ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring] at hm
    have h₁ := hp k (by omega)
    have h₂ := hp (k + 2) hk
    refine le_of_sq_le_sq ?_ (add_nonneg h₁ h₂)
    nlinarith only [hm, sq_nonneg (pair ν i k G G - pair ν i (k + 2 : ℕ) G G)]) hn
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  have h₀ := hp 0 (Nat.zero_le _)
  have h₁ := pair_le_square hr hG.1 i D
  linarith only [h₀, h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
