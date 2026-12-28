module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The high even readings on local patches distinguish probe-normalized
laws. The two-point reading is recovered by separating the dipoles.
The argument allows a different positive weight at each law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Thermal.Crossing.Coulomb (four)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {b c r : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hP hQ

theorem line_eq_of_four (hr : 0 < r)
    (h : ∀ᶠ t in atTop, b ^ 4 * four (Magnetic.kernel P) (Pair.points r t) =
      c ^ 4 * four (Magnetic.kernel Q) (Pair.points r t)) :
    b ^ 2 * line P r = c ^ 2 * line Q r := by
  have he := tendsto_nhds_unique_of_eventuallyEq
    ((Pair.factor hν hS hp hP hr).const_mul (b ^ 4))
    ((Pair.factor hν hS hp hQ hr).const_mul (c ^ 4)) h
  apply (sq_eq_sq₀ (mul_nonneg (sq_nonneg b) (line_order hν hS hp hP hr le_rfl).1)
    (mul_nonneg (sq_nonneg c) (line_order hν hS hp hQ hr le_rfl).1)).mp
  simpa only [mul_pow, ← pow_mul] using! he

omit hν hS hp hP hQ in
private theorem empty_eq (μ : FieldLaw 2) (l : Fin 0 → Fin 2) (x : Config 2 0) :
    Magnetic.kernel μ 0 l x = 1 := by
  have hi : Function.Injective x := Function.injective_of_subsingleton _
  simp [Magnetic.kernel, hi, FirstZero.Ball.RealWord, mixedMoment]
  exact tendsto_const_nhds.limUnder_eq

theorem kernel_eq_of_even
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ x : Config 2 n, Function.Injective x ∧
        ∀ᶠ y in 𝓝 x, b ^ n * Magnetic.kernel P n l y = c ^ n * Magnetic.kernel Q n l y)
    (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    b ^ n * Magnetic.kernel P n l x = c ^ n * Magnetic.kernel Q n l x := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hP
  obtain ⟨_, _, hr', hk', ha'⟩ := Magnetic.reconstructs hν hS hp hQ
  have he (k : ℕ) (hk : 4 ≤ k) (he : Even k) (l : Fin k → Fin 2) {x : Config 2 k}
      (hx : Function.Injective x) :
      b ^ k * Magnetic.kernel P k l x = c ^ k * Magnetic.kernel Q k l x := by
    obtain ⟨y, hy, hm⟩ := h k hk he l
    have ha₁ : AnalyticOnNhd ℝ (Magnetic.kernel P k l) {x | Function.Injective x} := ha k l
    have ha₂ : AnalyticOnNhd ℝ (Magnetic.kernel Q k l) {x | Function.Injective x} := ha' k l
    have hu := (analyticOnNhd_const (v := b ^ k)).mul ha₁
    have hv := (analyticOnNhd_const (v := c ^ k)).mul ha₂
    exact hu.eqOn_of_preconnected_of_eventuallyEq hv (UniqueCFT.isPreconnected_distinct_config k)
      hy hm hx
  rcases Nat.even_or_odd n with hen | hn
  · by_cases hn : 4 ≤ n
    · exact he n hn hen l hx
    have h02 : n = 0 ∨ n = 2 := by obtain ⟨a, ha⟩ := hen; omega
    rcases h02 with rfl | rfl
    · rw [empty_eq P, empty_eq Q, pow_zero, pow_zero]
    have hxy := hx.ne (by decide : (0 : Fin 2) ≠ 1)
    have hu := radius_pos (sub_ne_zero.mpr hxy)
    have ha : b^2 * line P (Interaction.radius (x 0 - x 1)) = c^2 * line Q (Interaction.radius (x 0 - x 1)) :=
      line_eq_of_four hν hS hp hP hQ hu ((eventually_gt_atTop _).mono fun _ ht =>
        he 4 le_rfl (by decide) (fun _ => 0) (Pair.distinct hu ht))
    have hl : l = ![l 0, l 1] := by funext i; fin_cases i <;> rfl
    have hy : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [hl, hy]
    erw [pair_line hν hS hp hP (l 0) (l 1) hxy, pair_line hν hS hp hQ (l 0) (l 1) hxy]
    split
    · exact ha
    · simp
  rw [Stress.Color.kernel_odd (cluster_orthogonal hν hS hP) hr.1 hk l hn x hx,
    Stress.Color.kernel_odd (cluster_orthogonal hν hS hQ) hr'.1 hk' l hn x hx,
    mul_zero, mul_zero]

theorem eq_of_even
    (h : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ x : Config 2 n, Function.Injective x ∧ Magnetic.kernel P n l =ᶠ[𝓝 x] Magnetic.kernel Q n l) :
    P = Q := by
  apply Magnetic.eq_of_kernel hν hS hp hP hQ
  simpa only [one_pow, one_mul] using!
    kernel_eq_of_even hν hS hp hP hQ (b := 1) (c := 1)
      (by simpa only [one_pow, one_mul] using! h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
