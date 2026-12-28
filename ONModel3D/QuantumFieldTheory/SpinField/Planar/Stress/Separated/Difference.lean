module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Difference.Step

/-!
# Identification of limits of lattice differences

Only local bounds with a repeated outer direction are used. For a fixed
small positive physical displacement, the lattice secant converges by
the preceding order. Its distance from the next forward difference
is uniformly bounded by the displacement times the local curvature bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

namespace Difference

private theorem tendsto_of_secants {D : ℕ → ℝ} {C L : ℝ} {g : ℝ → ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 L))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 (g t)) ∧
      ∀ᶠ k in atTop, |Q k - D k| ≤ t * C) :
    Tendsto D atTop (𝓝 L) := by
  have hC : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul] using (hi.mul_const C)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨t, ⟨⟨Q, hQ, hD⟩, ht⟩, hc⟩ :=
    ((h.and (Metric.tendsto_nhds.mp hg _ hε3)).and (hC.eventually_lt_const hε3)).exists
  filter_upwards [hD, Metric.tendsto_nhds.mp hQ _ hε3] with k hk hq
  have hkd : dist (D k) (Q k) ≤ t * C := by rw [dist_comm, Real.dist_eq]; exact hk
  exact (dist_triangle4 (D k) (Q k) (g t) L).trans_lt (by linarith only [hkd, hc, hq, ht])

variable {n : ℕ}

/-- Uniform bound for a fixed list of differences on every compact set of
distinct centers. -/
def LocallyBounded (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ)
    (I : List (Fin n × Fin 3)) : Prop :=
  ∀ L : Set (Config 2 n), IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x : Fin n → Site, position (a k) ∘ x ∈ L →
      |differences (a k) I (F k) x| ≤ C

/-- Limit of one difference list along moving centers. -/
def Converges (a : ℕ → Spacing) (F : ℕ → (Fin n → Site) → ℝ)
    (I : List (Fin n × Fin 3)) (c : ℝ) (G : Config 2 n → ℝ) : Prop :=
  ∀ (x : ℕ → Fin n → Site) (y : Config 2 n),
    Function.Injective y → Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
      Tendsto (fun k => differences (a k) I (F k) (x k)) atTop (𝓝 (c * G y))

variable {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ}
    {G : Config 2 n → ℝ} {c : ℝ} {I : List (Fin n × Fin 3)} {p : Fin n × Fin 3}

private theorem shift_dist (p : Fin n × Fin 3) (y : Config 2 n) {t : ℝ} (ht : 0 ≤ t) :
    dist (y + t • tangent p) y = t := by
  rw [add_comm y, dist_add_self_left, norm_smul, tangent_norm, mul_one,
    Real.norm_eq_abs, abs_of_nonneg ht]

/-- A fixed physical coordinate secant in the local chart determines one
additional difference. -/
theorem Converges.next (h : Converges a F I c G) (ha : Vanishing a)
    (hG : ContDiffOn ℝ ∞ G {x | Function.Injective x}) (hb : LocallyBounded a F (p :: p :: I)) :
    Converges a F (p :: I) c (fun y => fderiv ℝ G y (tangent p)) := by
  intro x y hy hx
  have hopen := (isOpen_injective_config n).mem_nhds hy
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hopen
  obtain ⟨C, hC, hbound⟩ := hb _ (isCompact_closedBall y r) (fun _ hm => hsub hm)
  have hd := ((hG.differentiableOn (by simp)).differentiableAt hopen).hasFDerivAt
  have hg := (hd.hasLineDerivAt (tangent p)).tendsto_slope_zero_right.const_mul c
  refine tendsto_of_secants (C := C) hg ?_
  have hhalf := half_pos hr
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r / 2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const hhalf
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with t ht htr
  change 0 < t at ht
  have hyt : Function.Injective (y + t • tangent p) := by
    apply hsub
    rw [Metric.mem_closedBall, shift_dist p y ht.le]
    linarith only [htr, hr]
  let m := fun k => ⌊t / (a k).val⌋₊
  let X := fun k => x k + m k • step p
  have hlen := tendsto_length ha ht.le
  have hX : Tendsto (fun k => position (a k) ∘ X k) atTop (𝓝 (y + t • tangent p)) := by
    simp only [X, position_shift]
    exact hx.add (hlen.smul tendsto_const_nhds)
  refine ⟨fun k => (differences (a k) I (F k) (X k) - differences (a k) I (F k) (x k)) /
    length (a k) t, ?_, ?_⟩
  · rw [smul_eq_mul, inv_mul_eq_div, ← mul_div_assoc, mul_sub]
    exact ((h X _ hyt hX).sub (h x y hy hx)).div hlen ht.ne'
  filter_upwards [hbound, hlen.eventually_const_lt ht, Metric.tendsto_nhds.mp hx _ hhalf]
    with k hk hpos hclose
  refine (difference_secant (a k) (F k) (x k) p I (m := m k) hC hpos ?_).trans
    (mul_le_mul_of_nonneg_right (length_le (a k) ht.le) hC)
  intro j hj
  have hjt : (j : ℝ) * (a k).val ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (a k).property.le).trans
      (length_le (a k) ht.le)
  apply hk
  rw [Metric.mem_closedBall, position_shift]
  refine (dist_triangle _ (position (a k) ∘ x k) y).trans ?_
  rw [shift_dist p _ (mul_nonneg (Nat.cast_nonneg j) (a k).property.le)]
  linarith only [hjt, hclose, htr]

/-- All mixed differences converge if the values converge and the twice
repeated coordinate difference of every order is locally bounded. -/
theorem Converges.all (h : Converges a F [] c G) (ha : Vanishing a)
    (hG : ContDiffOn ℝ ∞ G {x | Function.Injective x})
    (hb : ∀ p I, LocallyBounded a F (p :: p :: I)) (I : List (Fin n × Fin 3)) :
    Converges a F I c (derivatives I G) := by
  induction I with
  | nil => exact h
  | cons p I ih => exact ih.next ha (contDiffOn_derivatives hG I) (hb p I)

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
