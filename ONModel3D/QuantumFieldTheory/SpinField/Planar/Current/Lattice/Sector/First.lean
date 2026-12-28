module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-!
# From the sixth moment to the first absolute moment

The sixth-moment control is applied to the bounded part of each wall
prediction. The part above a high level is small in the first absolute
moment, by more than the square of the radius, and is treated at the next
larger radius. The sum of these steps bounds the mirror norm by the free
absolute prediction on the initial wall.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open Gap.Report (trim trim_le trim_bounded trim_support)
open Displacement.Report (wall wall_test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s t h : ℕ}
  {P : Parity} {M A a C D K : ℝ}

theorem moment_sup (hX : IsBoundedObservable X) (hb : ∀ σ, |X σ| ≤ M) (r : ℕ) :
    moment r X ≤ M ^ 6 := by
  change (∫ σ, |X σ| ^ 6 ∂(freeCube (2 * r)).toMeasure) ≤ M ^ 6
  have h := integral_mono ((bounded_pow hX 6).integrable (freeCube (2 * r)))
    (integrable_const (M ^ 6)) (fun σ => pow_le_pow_left₀ (abs_nonneg _) (hb σ) 6)
  exact h.trans_eq (by simp)

theorem test_enlarge (hX : Test r X P) (h : r ≤ s) : Test s X P :=
  ⟨hX.bounded, dependsOn_box_mono h hX.support, hX.invariant, hX.odd⟩

theorem trim_tail (M : ℝ) (X : Observable) : trim X M = X - tail M X := by
  funext σ
  simp only [trim, tail, Pi.sub_apply]
  by_cases h : |X σ| ≤ M
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), sub_self]

theorem test_trim (hX : Test r X P) (M : ℝ) : Test r (trim X M) P := by
  rw [trim_tail]
  exact hX.sub (hX.high M)

/-- One integer ratio makes the high part contract after the square is paid. -/
theorem exists_ratio (ha : 2 < a) (C : ℝ) :
    ∃ b : ℕ, 512 ≤ b ∧ C * ((b : ℝ) ^ 2 * ((1 : ℝ) / b) ^ a) ≤ 1 / 2 := by
  have h₁ : Tendsto (fun b : ℕ => C * (b : ℝ) ^ (-(a - 2))) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h₁
  obtain ⟨b, hb, hs⟩ := ((eventually_ge_atTop 512).and
    (h₁.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨b, hb, (le_of_eq ?_).trans hs⟩
  have hp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [one_div, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_two, ← Real.rpow_add hp]
  congr 2
  ring

/-- The induction. All constants are fixed before the class and the radii. -/
theorem first_step (hν : IsFreeBoundaryState betaChi ν) {b N : ℕ} (hb : 512 ≤ b)
    (hC : 0 < C) (hD : 0 < D) (hN : 0 < N)
    (hc : ∀ t : ℕ, N ≤ t → ∀ s : ℕ, 512 * t ≤ s → ∀ X : Observable, IsBoundedObservable X →
      DependsOn X (box t : Set Site) →
        prediction (X - trim (gibbsAverage (box (s - 1)) X) (C * prediction X t)) s ≤
          C * ((t : ℝ) / s) ^ a * prediction X t)
    (hm : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ D * prediction X r)
    (hr : C * ((b : ℝ) ^ 2 * ((1 : ℝ) / b) ^ a) ≤ 1 / 2)
    (hK : D * (8 * b) ^ 2 ≤ K) (hK' : 2 * (C * (b : ℝ) ^ 2) ≤ K) (hA : 1 ≤ A) :
    ∀ n t h : ℕ, h - t = n → N ≤ t → 8 * t < h →
      (∀ s, t ≤ s → s ≤ h → Control ν A 2 s h P) → ∀ X, Test t X P →
        mirror ν X h ≤ K * A * ((t : ℝ) / h) ^ 2 * prediction X t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t h hn ht hh hctl X hX
    have ht₀ : 0 < t := by omega
    have hh₀ : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have ht₁ : (0 : ℝ) < t := by exact_mod_cast ht₀
    have hb₁ : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hp := prediction_nonneg X t
    have hKp : 0 < K := lt_of_lt_of_le (by positivity) hK'
    have hl := hX.local ν
    have h₀ := hm t ht₀ X hl.measurable hl.memLp hl.dependsOn h hh
    rcases hp.eq_or_lt with hz | hpos
    · rw [← hz, mul_zero] at h₀ ⊢
      exact h₀
    rcases le_or_gt h (8 * (b * t)) with hsmall | hlarge
    · refine h₀.trans (mul_le_mul_of_nonneg_right ?_ hp)
      have hq : 1 ≤ 8 * (b : ℝ) * ((t : ℝ) / h) := by
        rw [← mul_div_assoc, one_le_div hh₀]
        calc
          (h : ℝ) ≤ ((8 * (b * t) : ℕ) : ℝ) := by exact_mod_cast hsmall
          _ = _ := by push_cast; ring
      calc
        D ≤ D * (8 * (b : ℝ) * ((t : ℝ) / h)) ^ 2 :=
          le_mul_of_one_le_right hD.le (one_le_pow₀ hq)
        _ = D * (8 * b) ^ 2 * ((t : ℝ) / h) ^ 2 := by ring
        _ ≤ K * ((t : ℝ) / h) ^ 2 := mul_le_mul_of_nonneg_right hK (by positivity)
        _ ≤ K * A * ((t : ℝ) / h) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hKp.le hA) (by positivity)
    · have hts : t < b * t := lt_mul_of_one_lt_left ht₀ (by omega)
      let L := C * prediction X t
      have hL : 0 < L := mul_pos hC hpos
      let B := trim (wall (b * t) X) L
      have hB : Test (b * t) B P := test_trim (wall_test hX (by omega) hts.le) L
      have hT : Test (b * t) (X - B) P := (test_enlarge hX hts.le).sub hB
      have hcut := hc t ht (b * t) (Nat.mul_le_mul_right t hb) X hX.bounded hX.support
      have h₁ := hctl (b * t) hts.le (by omega) B L hB hL
        (moment_sup hB.bounded (trim_le _ hL.le) _)
      have h₂ := ih (h - b * t) (by omega) (b * t) h rfl (by omega) hlarge
        (fun s hs hs' => hctl s (hts.le.trans hs) hs') _ hT
      have hsum := add_le hν ((hT.local ν).enlarge (by omega : b * t ≤ h))
        ((hB.local ν).enlarge (by omega))
      rw [sub_add_cancel] at hsum
      have hratio : ((t : ℝ) / ((b * t : ℕ) : ℝ)) = 1 / b := by
        rw [Nat.cast_mul]
        field_simp
      rw [hratio] at hcut
      have hscale : (((b * t : ℕ) : ℝ) / h) = b * ((t : ℝ) / h) := by
        rw [Nat.cast_mul, mul_div_assoc]
      have hA₀ : 0 ≤ A := zero_le_one.trans hA
      have h₃ : mirror ν (X - B) h ≤ K * A * ((t : ℝ) / h) ^ 2 * prediction X t / 2 := by
        refine (h₂.trans (mul_le_mul_of_nonneg_left hcut (by positivity))).trans ?_
        rw [hscale]
        calc
          _ = K * A * ((t : ℝ) / h) ^ 2 * prediction X t *
              (C * ((b : ℝ) ^ 2 * ((1 : ℝ) / b) ^ a)) := by ring
          _ ≤ K * A * ((t : ℝ) / h) ^ 2 * prediction X t * (1 / 2) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
          _ = _ := by ring
      have h₄ : mirror ν B h ≤ K * A * ((t : ℝ) / h) ^ 2 * prediction X t / 2 := by
        refine h₁.trans ?_
        unfold bound
        rw [Real.rpow_two, hscale]
        calc
          _ = 2 * (C * (b : ℝ) ^ 2) * (A * ((t : ℝ) / h) ^ 2 * prediction X t / 2) := by
            unfold L
            ring
          _ ≤ K * (A * ((t : ℝ) / h) ^ 2 * prediction X t / 2) :=
            mul_le_mul_of_nonneg_right hK' (by positivity)
          _ = _ := by ring
      linarith only [hsum, h₃, h₄]

/-- First-moment control at one mirror, from sixth-moment control at the
same mirror for all larger radii. The factor K does not depend on A. -/
theorem first (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧ ∀ (P : Parity) (A : ℝ), 1 ≤ A → ∀ t h : ℕ, N ≤ t →
      8 * t < h → (∀ s, t ≤ s → s ≤ h → Control ν A 2 s h P) → ∀ X, Test t X P →
        mirror ν X h ≤ K * A * ((t : ℝ) / h) ^ 2 * prediction X t := by
  obtain ⟨a, C, ha, hC, hc⟩ := cuts ht
  obtain ⟨D, hD, hm⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨b, hb, hr⟩ := exists_ratio ha C
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let K := max (D * (8 * (b : ℝ)) ^ 2) (2 * (C * (b : ℝ) ^ 2))
  have hb₁ : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨K, lt_max_of_lt_left (by positivity), max N 1, by omega, ?_⟩
  intro P A hA t h htN hh hctl X hX
  exact first_step hν hb hC hD (by omega : 0 < max N 1)
    (fun t ht => hN t ((le_max_left _ _).trans ht)) hm hr
    (le_max_left _ _) (le_max_right _ _) hA _ t h rfl htN hh hctl X hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
