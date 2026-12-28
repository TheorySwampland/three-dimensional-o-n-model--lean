module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Allocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Newton

/-!
# Uniform holomorphic disks for a tangential lattice slide

At any integer center the relative translations on a proportional
interval are the exact samples of a holomorphic polynomial. The bound
uses only the two reflection squares. The center may be chosen on the
entire translation axis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open Filter Metric
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i k : Fin 3}
  {h l : ℤ} {X Y : Observable} {C : ℝ}

/-- The radius is measured in lattice units. The two normals need not
be symmetric about the origin, and their levels may have either sign. -/
theorem analytic_disk (hr : IsReflectionPositiveState ν.toMeasure)
    (hik : i ≠ k) (hX : Local (lower i l) X) (hY : Local (upper i h) Y)
    (hC : 0 ≤ C) (hx : pair ν i l X X ≤ C) (hy : pair ν i h Y Y ≤ C)
    {R : ℕ} (hR : 0 < R) (hgap : l + (ratioCost * (2*R) : ℕ) ≤ h) (t : ℤ) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ‖P z‖ ≤ C * 2) ∧
      ∀ j : ℤ, |j| ≤ (R : ℤ) →
        P j = (raw ν X (shift (Pi.single k (t + j)) Y) : ℂ) := by
  let b : Site := Pi.single k (t - R)
  let f := correlation ν k X (shift b Y)
  have hb : b i = 0 := by simp [b,hik]
  have H (m : ℕ) := coefficient (m := m) hr hik hX (hY.move hb) hC hx
    ((pair_shift hr hY.1 hY.1 h hb).le.trans hy) hgap
  refine ⟨Newton.series f R,Newton.differentiable _ _,fun z hz =>
    Newton.series_bound hR hC (fun _ hm => H _ hm) (by simpa [mem_closedBall] using hz),?_⟩
  intro j hj
  let a := (j + R).toNat
  have ha : (a : ℤ) = j + R := Int.toNat_of_nonneg (by rw [abs_le] at hj; omega)
  have ha' : a ≤ 2*R := by rw [abs_le] at hj; omega
  have hj' : (a : ℂ) - R = (j : ℂ) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast ha
  have he : f a = raw ν X (shift (Pi.single k (t + j)) Y) := by
    unfold f correlation
    rw [shift_shift]
    congr 2
    funext v
    by_cases hv : v = k
    · subst v
      simp only [b,Pi.add_apply,Pi.single_eq_same]
      omega
    simp [b,hv]
  exact (congrArg (Newton.series f R) hj'.symm).trans
    ((Newton.series_node f ha').trans (congrArg Complex.ofReal he))

/-- In physical units one positive lower bound on the gap gives one
interpolation radius, uniformly over all centers and all sufficiently
fine lattice spacings. -/
theorem tangential_disk (hr : IsReflectionPositiveState ν.toMeasure)
    (hik : i ≠ k) (hX : Local (lower i l) X) (hY : Local (upper i h) Y)
    (hC : 0 ≤ C) (hx : pair ν i l X X ≤ C) (hy : pair ν i h Y Y ≤ C)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hgap : 4 * ratioCost * r ≤ ((h : ℝ) - l) * a) (t : ℤ) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖P z‖ ≤ C * 2) ∧
      ∀ j : ℤ, |(j : ℝ) * a| ≤ r →
        P (((j : ℝ) * a : ℝ) : ℂ) = (raw ν X (shift (Pi.single k (t+j)) Y) : ℂ) := by
  let R := ⌈r / a⌉₊
  have haR : r / a ≤ (R : ℝ) := Nat.le_ceil _
  have hRa : (R : ℝ) * a ≤ 2 * r := by
    have h := Nat.ceil_lt_add_one (div_nonneg (ha.le.trans har) ha.le)
    have he : (R : ℝ) * a < (r / a + 1) * a := mul_lt_mul_of_pos_right h ha
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at he
    linarith
  have hR : 0 < R := Nat.cast_pos.mp ((div_pos (ha.trans_le har) ha).trans_le haR)
  have hh : l + (ratioCost * (2*R) : ℕ) ≤ h := by
    have h₁ : (ratioCost : ℝ) * (2 * R) ≤ (h : ℝ) - l := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [hgap,mul_le_mul_of_nonneg_left hRa (Nat.cast_nonneg (α := ℝ) ratioCost)]
    exact_mod_cast (le_sub_iff_add_le'.mp h₁)
  obtain ⟨G,hG,hb,he⟩ := analytic_disk hr hik hX hY hC hx hy hR hh t
  refine ⟨fun z => G (z / a),hG.comp (differentiable_id.div_const _),?_,?_⟩
  · intro z hz
    apply hb
    rw [mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    rw [mem_closedBall,dist_zero_right] at hz
    exact (div_le_div_of_nonneg_right hz ha.le).trans haR
  intro j hj
  rw [abs_mul,abs_of_pos ha] at hj
  have hj' : |j| ≤ (R : ℤ) := by
    exact_mod_cast ((le_div_iff₀ ha).mpr hj).trans haR
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  dsimp only
  rw [Complex.ofReal_mul,mul_div_cancel_right₀ _ hne,Complex.ofReal_intCast,he j hj']

/-- A common disk in the rescaled slide variable, valid in particular
throughout the interval of terminal displacements from 10n to 11n. -/
theorem uniform_disk (hr : IsReflectionPositiveState ν.toMeasure)
    (hik : i ≠ k) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {X Y : ℕ → Observable} {l h : ℕ → ℤ} (hC : 0 ≤ C)
    (hx : ∀ᶠ j in atTop, Local (lower i (l j)) (X j) ∧ pair ν i (l j) (X j) (X j) ≤ C)
    (hy : ∀ᶠ j in atTop, Local (upper i (h j)) (Y j) ∧ pair ν i (h j) (Y j) (Y j) ≤ C)
    (hgap : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (h j : ℝ) - l j) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ t : ℤ, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖P z‖ ≤ C * 2) ∧
      ∀ b : ℤ, |(b : ℝ) / n j| ≤ r →
        P (((b : ℝ) / n j : ℝ) : ℂ) =
          (raw ν (X j) (shift (Pi.single k (t+b)) (Y j)) : ℂ) := by
  obtain ⟨c,hc,hg⟩ := hgap
  let r := c / (4 * (ratioCost : ℝ))
  have hk : (0 : ℝ) < ratioCost := Nat.cast_pos.mpr ratioCost_pos
  have hr' : 0 < r := by unfold r; positivity
  have ha : Tendsto (fun j => (n j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  refine ⟨r,hr',?_⟩
  filter_upwards [hx,hy,hg,ha.eventually_lt_const hr',hn.eventually (eventually_gt_atTop 0)]
    with j hxj hyj hgj haj hnj
  intro t
  have hnj' : (0 : ℝ) < n j := Nat.cast_pos.mpr hnj
  have he : 4 * ratioCost * r ≤ ((h j : ℝ) - l j) * (n j : ℝ)⁻¹ := by
    rw [show 4 * (ratioCost : ℝ) * r = c from mul_div_cancel₀ _ (by positivity),
      ← div_eq_mul_inv,le_div_iff₀ hnj']
    exact hgj
  simpa only [div_eq_mul_inv] using
    tangential_disk hr hik hxj.1 hyj.1 hC hxj.2 hyj.2 (inv_pos.mpr hnj') haj.le he t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
