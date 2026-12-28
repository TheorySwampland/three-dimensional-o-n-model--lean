module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! A finite magnetic detector in a volume window. Flipping the hidden
sign of a selected cluster changes its score by at most twice the product
of the Lipschitz constant, the window bound and the cluster's own mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Colour
open StatisticalMechanics.FixedCenter.Large

/-- A finite family of real-colour readings. Its size, windows and decision
rule can change with the lattice. The score uses the sup norm. -/
structure Detector where
  count : ℕ
  colour : Fin count → Fin 2
  window : Fin count → Site → ℝ
  score : (Fin count → ℝ) → ℝ
  C : ℝ
  L : ℝ
  bound_pos : 0 < C
  lip_pos : 0 < L
  bound : ∀ j x, |window j x| ≤ C
  lip : ∀ s t, |score s - score t| ≤ L * ‖s - t‖

/-- Flip only the specified colour and only within the selected cluster. -/
def reset (a : Local) (k : Leg) (z : Site) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  Sign.flip k.1 (fun x => if a.cluster k.1 x = a.cluster k.1 z then -1 else 1) σ

theorem reset_hidden (a : Local) (k : Leg) (z : Site) (σ : SpinConfiguration 2) (x : Site) :
    (reset a k z σ x).val k.1 = (if a.cluster k.1 x = a.cluster k.1 z then -(σ x).val k.1
      else (σ x).val k.1) := by
  have he := Sign.flip_hidden (N := 2) (a := k.1)
    (fun y => if a.cluster k.1 y = a.cluster k.1 z then -1 else 1) σ x
  exact he.trans (by split <;> simp [Sign.unit])

theorem reset_other (a : Local) (k : Leg) (z : Site) (σ : SpinConfiguration 2) (x : Site)
    {j : Fin 2} (hj : j ≠ k.1) : (reset a k z σ x).val j = (σ x).val j :=
  Sign.flip_other (N := 2) (a := k.1) (k := j) _ σ x hj

namespace Detector

variable (D : Detector) {t b : ℝ} {n : ℕ} {σ : SpinConfiguration 2} {a : Local}

def table (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) (j : Fin D.count) : ℝ :=
  ∑ x : ↥(sites t n), D.window j x * (σ x).val (D.colour j) / unit t n

def read (t : ℝ) (n : ℕ) (σ : SpinConfiguration 2) : ℝ := D.score (D.table t n σ)

theorem depends (t : ℝ) (n : ℕ) : DependsOn (D.read t n) (sites t n : Set Site) := by
  intro σ τ he
  refine congrArg D.score (funext fun j => Finset.sum_congr rfl fun x _ => ?_)
  rw [he x x.property]

theorem continuous (t : ℝ) (n : ℕ) : Continuous (D.read t n) := by
  have hl : LipschitzWith ⟨D.L, D.lip_pos.le⟩ D.score :=
    LipschitzWith.of_dist_le_mul fun s u => by
      rw [Real.dist_eq, dist_eq_norm]
      exact D.lip s u
  refine hl.continuous.comp (continuous_pi fun j => ?_)
  unfold table
  fun_prop

private theorem site_bound (ht : 0 < t) (hn : 0 < n)
    (k : Leg) (z : Site) (j : Fin D.count) (x : Site) :
    |D.window j x * (σ x).val (D.colour j) / unit t n -
      D.window j x * (reset a k z σ x).val (D.colour j) / unit t n| ≤
      2 * D.C * (if a.cluster k.1 x = a.cluster k.1 z then leg t n σ k x else 0) := by
  have hu := unit_pos ht hn
  have hC := D.bound_pos
  by_cases hj : D.colour j = k.1
  · rw [hj, reset_hidden]
    by_cases hx : a.cluster k.1 x = a.cluster k.1 z
    · simp only [ite_eq_left hx, mul_neg, neg_div, sub_neg_eq_add, ← two_mul, abs_mul, abs_div,
        abs_of_pos hu, leg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (D.bound j x) (by norm_num)) (abs_nonneg _)) hu.le
    · simp [hx]
  · rw [reset_other _ _ _ _ _ hj, sub_self, abs_zero]
    unfold leg
    exact mul_nonneg (by positivity) (ite_nonneg (div_nonneg (abs_nonneg _) hu.le) le_rfl)

theorem change (ht : 0 < t) (hn : 0 < n) (a : Local) (k : Leg) (z : Site)
    (σ : SpinConfiguration 2) :
    |D.read t n σ - D.read t n (reset a k z σ)| ≤
      D.L * (2 * D.C * mass a.cluster (fun _ => a.cluster k.1 z) t n σ k) := by
  have hm : 0 ≤ mass a.cluster (fun _ => a.cluster k.1 z) t n σ k :=
    Finset.sum_nonneg fun _ _ =>
      ite_nonneg (div_nonneg (abs_nonneg _) (unit_pos ht hn).le) le_rfl
  refine (D.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ D.lip_pos.le)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.bound_pos.le) hm)).mpr
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs, table, table, ← Finset.sum_sub_distrib, mass, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => D.site_bound ht hn k z j x)

/-- A score gap of one third forces a positive physical mass. -/
theorem mass_lower (ht : 0 < t) (hn : 0 < n) (hb : 6 * D.L * D.C * b ≤ 1)
    (k : Leg) (z : Site) (h : 2 / 3 ≤ D.read t n σ)
    (hr : D.read t n (reset a k z σ) ≤ 1 / 3) :
    b ≤ mass a.cluster (fun _ => a.cluster k.1 z) t n σ k := by
  have hl := D.lip_pos
  have hc := D.bound_pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6 * D.L * D.C)
  linarith only [hb, h, hr, (le_abs_self _).trans (D.change ht hn a k z σ)]

end Detector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
