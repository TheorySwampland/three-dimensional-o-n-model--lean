module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import Mathlib.Tactic.Linarith

/-! The two strict powers of the lattice axis pass to every pair of
positive physical radii. In particular the Coulomb endpoint is excluded
without first assuming that the field law is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Threshold Thermal.Reheat
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {η : ℝ}

theorem Growth.unit (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    0 < line μ 1 := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hμ
  obtain ⟨c, hc, ha⟩ := h.anchor
  obtain ⟨l, _, hL, _, hb⟩ := calibration hν hS hp
  have hf := tendsto_axial hν hS hp hn ht hl (m := n) one_pos
    (tendsto_const_nhds.congr fun j => (div_self (Nat.cast_pos.mpr (hn j)).ne').symm)
  have hle : c * l ≤ 2 * line μ 1 := by
    apply ge_of_tendsto hf
    filter_upwards [hb n hn ht] with j hj
    refine (mul_le_mul_of_nonneg_left hj.1 hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha _ (hn j)) (sq_nonneg _)
  linarith only [hle, mul_pos hc hL]

theorem Growth.strict (h : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    Strict (line μ) η := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hμ
  obtain ⟨c, C, hc, hC, hx⟩ := h.powers
  let m := fun (r : ℝ) (j : ℕ) => ⌊r * (n j : ℝ)⌋₊
  let f := fun (r : ℝ) (j : ℕ) => factor ν S p (n j) (hn j) * axial ν (m r j)
  have hlim (r : ℝ) (hr : 0 < r) : Tendsto (f r) atTop (𝓝 (2 * line μ r)) :=
    tendsto_axial hν hS hp hn ht hl hr
      ((tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop.comp ht))
  have hboth (x y : ℝ) (hx' : 0 < x) (hxy : x ≤ y) :
      c * (y / x) ^ (1 + η) * line μ y ≤ line μ x ∧
      line μ x ≤ C * (y / x) ^ (3 / 2 - η) * line μ y := by
    have hy := hx'.trans_le hxy
    let t := fun j => (m y j : ℝ) / m x j
    have hr : Tendsto t atTop (𝓝 (y / x)) := floor_ratio ht hx' hy
    have hb : ∀ᶠ j in atTop, c * t j ^ (1 + η) * f y j ≤ f x j ∧
        f x j ≤ C * t j ^ (3 / 2 - η) * f y j := by
      filter_upwards [((tendsto_nat_floor_mul_atTop _ hx').comp ht).eventually_ge_atTop 1]
        with j hj
      have hle : m x j ≤ m y j := Nat.floor_mono
        (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
      obtain ⟨h₁, h₂⟩ := hx _ _ hj hle
      dsimp only [f, t]
      rw [mul_left_comm (c * _), mul_left_comm (C * _)]
      exact ⟨mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩
    have hm (a b : ℝ) := ((hr.rpow_const (p := b)
      (.inl (div_pos hy hx').ne')).const_mul a).mul (hlim y hy)
    have h₁ := le_of_tendsto_of_tendsto (hm c _) (hlim x hx') (hb.mono fun _ hj => hj.1)
    have h₂ := le_of_tendsto_of_tendsto (hlim x hx') (hm C _) (hb.mono fun _ hj => hj.2)
    constructor <;> linarith only [h₁, h₂]
  refine ⟨h.gap, ?_, c, C, hc, hC, hboth⟩
  intro x hxp
  have h1 := h.unit hν hS hp hμ
  rcases le_total x 1 with hx1 | h1x
  · exact lt_of_lt_of_le (by positivity) (hboth x 1 hxp hx1).1
  exact pos_of_mul_pos_right (h1.trans_le (hboth 1 x one_pos h1x).2) (by positivity)

theorem exponent_bounds {G : ℝ → ℝ} {q : ℝ} (h : Strict G η)
    (he : ∀ x : ℝ, 0 < x → G x = G 1 * x ^ (-q)) :
    1 + η ≤ q ∧ q ≤ 3 / 2 - η := by
  obtain ⟨c, C, hc, _, hh⟩ := h.ratio
  have hb : ∀ᶠ j : ℕ in atTop, c * (j : ℝ) ^ (1 + η) ≤ (j : ℝ) ^ q ∧
      (j : ℝ) ^ q ≤ C * (j : ℝ) ^ (3 / 2 - η) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hx := hh 1 j one_pos (Nat.one_le_cast.mpr hj)
    rw [div_one, he j hj', Real.rpow_neg hj'.le,
      ← div_eq_mul_inv (G 1), div_div_eq_mul_div, mul_div_cancel_left₀ _ (h.positive 1 one_pos).ne'] at hx
    exact hx
  constructor
  · exact le_of_not_gt fun hq => Thermal.incompatible_powers
      (cov := fun j => (j : ℝ) ^ q) tendsto_natCast_atTop_atTop hq hc
      (C := 1) (hb.frequently.mono fun _ hj => ⟨hj.1, (one_mul _).ge⟩)
  exact le_of_not_gt fun hq => Thermal.incompatible_powers
    (cov := fun j => (j : ℝ) ^ q) tendsto_natCast_atTop_atTop hq one_pos
    (C := C) (hb.frequently.mono fun _ hj => ⟨(one_mul _).le, hj.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
