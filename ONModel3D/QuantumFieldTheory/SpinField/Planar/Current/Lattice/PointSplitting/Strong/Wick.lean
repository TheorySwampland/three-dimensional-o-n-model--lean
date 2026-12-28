module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Proxy
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

/-!
# Pairings of a spin word with two differently colored ends

The two ends cannot be paired with each other. Every pairing costs one
row for each remaining spin, with the two-point power at the physical
positions. The sites can move by half a spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian NonGaussian.Pairing Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Geometry (radius_neg radius_pos)
open Insertion (word endRow endRow_bounds)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ : ℝ} {n : ℕ}

/-- The physical ends of a pair followed by the spins. -/
def ends (u w : Point 2) (y : Config 2 n) : Config 2 (n + 2) := Fin.cons u (Fin.cons w y)

/-- One weight for each position, trivial at the two ends. -/
def row (γ : ℝ) (u w : Point 2) (y : Config 2 n) : Fin (n + 2) → ℝ :=
  Fin.cons 1 (Fin.cons 1 (endRow γ u w y))

theorem row_one (γ : ℝ) (u w : Point 2) (y : Config 2 n) (a : Fin (n + 2)) :
    1 ≤ row γ u w y a := by
  refine Fin.cases le_rfl (fun b => Fin.cases le_rfl (fun c => ?_) b) a
  exact (endRow_bounds γ u w y c).1

/-- An allowed pair is dominated by the product of its two weights. -/
theorem row_edge (γ : ℝ) {i j : Fin 2} (hij : i ≠ j) (l : Fin n → Fin 2) (u w : Point 2)
    (y : Config 2 n) {a b : Fin (n + 2)} (hab : a < b) (hc : word i j l a = word i j l b) :
    radius (ends u w y b - ends u w y a) ^ (-(2 * γ)) ≤ row γ u w y a * row γ u w y b := by
  have hd := row_one γ u w y
  have hb₀ := le_mul_of_one_le_left (zero_le_one.trans (hd b)) (hd a)
  have ha₀ := le_mul_of_one_le_right (zero_le_one.trans (hd a)) (hd b)
  have hr (a : Fin n) := endRow_bounds γ u w y a
  revert hab hc hb₀ ha₀
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · exact fun hab => (lt_irrefl _ hab).elim
  · refine Fin.cases ?_ (fun b => ?_) b
    · exact fun _ hc => (hij hc).elim
    · exact fun _ _ hb₀ _ => (hr b).2.1.trans hb₀
  · exact fun hab => (Fin.not_lt_zero _ hab).elim
  · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun hab => (lt_irrefl _ hab).elim
    · exact fun _ _ hb₀ _ => (hr b).2.2.1.trans hb₀
    · exact fun hab => (Fin.not_lt_zero _ (Fin.succ_lt_succ_iff.mp hab)).elim
    · intro hab _ _ ha₀
      have hs := (hr a).2.2.2 b (Fin.succ_lt_succ_iff.mp (Fin.succ_lt_succ_iff.mp hab))
      rw [← radius_neg, neg_sub] at hs
      exact hs.trans ha₀

/-- The distance of two sites controls that of the physical positions. -/
theorem site_radius {a : Spacing} {p q : Site} {x y : Point 2}
    (hp : ‖position a p - x‖ ≤ a.val / 2) (hq : ‖position a q - y‖ ≤ a.val / 2) :
    radius (y - x) / 2 ≤ a.val * (‖q - p‖ + 1) := by
  have h₁ := Lattice.Contact.position_dist a q p
  rw [dist_eq_norm] at h₁
  have he : y - x = (position a q - position a p) - (position a q - y) + (position a p - x) := by
    abel
  have h₂ : ‖y - x‖ ≤ ‖position a q - position a p‖ + ‖position a q - y‖ +
      ‖position a p - x‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have h₃ := Multiple.radius_le_norm (y - x)
  linarith

theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hγ : Δ < γ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ a : Spacing in atBot, ∀ (n : ℕ) (i j : Fin 2), i ≠ j →
      ∀ (l : Fin n → Fin 2) (p : Fin (n + 2) → Site) (u w : Point 2) (y : Config 2 n),
        Function.Injective (ends u w y) → (∀ k, ‖position a (p k) - ends u w y k‖ ≤ a.val / 2) →
        (z a).val ^ (n + 2) * |spinMoment ν (word i j l) p| ≤
          (((n : ℝ) + 3) * D) ^ (n + 2) * ∏ k, endRow γ u w y k := by
  have hγ₀ : 0 < γ := (one_half_pos.trans h.lower).trans hγ
  obtain ⟨C, hC, hc⟩ := Stress.Fixed.Construction.magnetic_lattice_bound hν hS h (p := 2 * γ)
    (by linarith)
  let T : ℝ := 2 ^ (2 * γ)
  have hT : 0 < T := Real.rpow_pos_of_pos two_pos _
  let D := C * (1 + T) + 1
  have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hc] with a ha n i j hij l p u w y hy hp
  let L := sameColor (word i j l) fun i j => twoPoint ν (p j - p i) / 2
  let d := row γ u w y
  have hd : ∀ k, 1 ≤ d k := row_one γ u w y
  have hz : 0 ≤ (z a).val := (z a).property.le
  have hL (i j : Fin (n + 2)) : 0 ≤ L i j := by
    unfold L sameColor
    split
    · exact div_nonneg (Threshold.twoPoint_nonneg hν _) zero_le_two
    · exact le_rfl
  have hDd (k : Fin (n + 2)) : 0 ≤ D * d k :=
    mul_nonneg (zero_le_one.trans hD) (zero_le_one.trans (hd k))
  have edge (b c : Fin (n + 2)) (hbc : b < c) :
      (z a).val * (z a).val * L b c ≤ (D * d b) * (D * d c) := by
    unfold L sameColor
    split
    case isFalse =>
      rw [mul_zero]
      exact mul_nonneg (hDd b) (hDd c)
    rename_i hcol
    have he := row_edge γ hij l u w y hbc hcol
    have h₁ := one_le_mul_of_one_le_of_one_le (hd b) (hd c)
    have hr : 0 < radius (ends u w y c - ends u w y b) :=
      radius_pos (sub_ne_zero.mpr (hy.ne hbc.ne'))
    have hs := Real.rpow_le_rpow_of_nonpos (half_pos hr) (site_radius (hp b) (hp c))
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * γ))
    rw [Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul] at hs
    have hg := ha (p c - p b)
    calc
      _ = ((z a).val ^ 2 * twoPoint ν (p c - p b)) / 2 := by ring
      _ ≤ (C * (1 + radius (ends u w y c - ends u w y b) ^ (-(2 * γ)) * T)) / 2 := by
        refine div_le_div_of_nonneg_right (hg.trans ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ ≤ (C * (1 + (d b * d c) * T)) / 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) zero_le_two
        exact add_le_add_right (mul_le_mul_of_nonneg_right he hT.le) 1
      _ ≤ D * (d b * d c) := by
        have h₂ : C * (1 + (d b * d c) * T) ≤ (C * (1 + T)) * (d b * d c) := by
          have := mul_le_mul_of_nonneg_left h₁ hC.le
          nlinarith
        have h₃ : (C * (1 + T)) * (d b * d c) ≤ D * (d b * d c) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans h₁)
        have h₄ : 0 ≤ C * (1 + (d b * d c) * T) := by positivity
        linarith
      _ ≤ D * D * (d b * d c) := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans hD) hD) (zero_le_one.trans h₁)
      _ = _ := by ring
  obtain ⟨h₀, h₁⟩ := spinMoment_bound hν (word i j l) p
  rw [abs_of_nonneg h₀]
  have hw := Stress.Insertion.Wick.weighted_pairs hL (fun _ => hz) hDd edge Finset.univ
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hw
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hz _)).trans (hw.trans_eq ?_)
  simp only [← mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hn : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
  rw [hn]
  simp only [d, row, Fin.cons_zero, Fin.cons_succ, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
