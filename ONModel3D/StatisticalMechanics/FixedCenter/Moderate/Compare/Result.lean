module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Level
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Defect

/-! Collected comparison inequalities for the dyadic torus with pendants,
research/critical-state/work/moderate.md, section 1. The constants `floor N`,
`response N` and `rise N` are positive and depend only on the number of components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open Large.Sign (View view)

variable {N : ℕ+} {β s h : ℝ} {a b c : Fin N} (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h)
  (k : ℕ)
include hab hβ hs hh

/-! ### Items 1 and 2 -/

theorem dyadic_covariance_le {f g : Vertex (DyadicTorus k) → ℝ} (hc : c ≠ b)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    |covariance (dyadicAction β a b k s h) (projection f c) (projection g c)| ≤
      mean (dyadicAction β a b k s h) fun σ => projection f b σ * projection g b σ :=
  pendant_covariance_le hab hβ hs hh _ hc hf hg

theorem dyadic_covariance_direction_le {f g : Vertex (DyadicTorus k) → ℝ} {d e : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hd : ∑ j ∈ Finset.univ.erase b, d j ^ 2 ≤ 1) (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) :
    |covariance (dyadicAction β a b k s h)
        (fun σ => ∑ j ∈ Finset.univ.erase b, d j * projection f j σ)
        (fun σ => ∑ j ∈ Finset.univ.erase b, e j * projection g j σ)| ≤
      mean (dyadicAction β a b k s h) fun σ => projection f b σ * projection g b σ :=
  pendant_covariance_direction_le hab hβ hs hh _ hf hg hd he

theorem dyadic_ward (v : Vertex (DyadicTorus k)) :
    h * ∑ y, mean (dyadicAction β a b k s h) (fun σ => (σ v).val b * (σ (.inr y)).val b) =
      mean (dyadicAction β a b k s h) (coordinate v a) :=
  pendant_ward hab hβ hs hh _ v

omit hh in
theorem dyadic_total_variance_le (hh : 0 < h) (hc : c ≠ b) :
    covariance (dyadicAction β a b k s h) (fun σ => ∑ x, (σ (.inr x)).val c)
        (fun σ => ∑ x, (σ (.inr x)).val c) ≤
      Fintype.card (DyadicTorus k) * level β a b k s h / h :=
  pendant_total_variance_le hab hβ hs _ hh hc

/-! ### Item 3 -/

omit hh in
theorem dyadic_row_le (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (x : DyadicTorus k) :
    ∑ y, mean (dyadicAction β a b k s h) (fun σ => (σ (.inl x)).val b * (σ (.inl y)).val b) ≤
      1 / (floor N * h) := by
  classical
  exact lattice_row_le hab hβ hs _ (dyadic_step_ne_zero k) hs1 hh1 hh x

omit hh in
theorem dyadic_lattice_variance_le (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) (hc : c ≠ b) :
    covariance (dyadicAction β a b k s h) (fun σ => ∑ x, (σ (.inl x)).val c)
        (fun σ => ∑ x, (σ (.inl x)).val c) ≤
      Fintype.card (DyadicTorus k) / (floor N * h) := by
  classical
  exact lattice_total_variance_le hab hβ hs _ (dyadic_step_ne_zero k) hs1 hh1 hh hc

omit hh in
theorem dyadic_smooth_variance_le (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) {f : View b → ℝ}
    {O : Set (View b)} (hO : IsOpen O) (hb : Metric.closedBall 0 1 ⊆ O) (hf : ContDiffOn ℝ 1 f O)
    {K : ℝ} (hK : ∀ z ∈ Metric.closedBall (0 : View b) 1, ‖fderiv ℝ f z‖ ≤ K) :
    covariance (dyadicAction β a b k s h) (fun σ => ∑ x, f (view b (σ (.inl x))))
        (fun σ => ∑ x, f (view b (σ (.inl x)))) ≤
      K ^ 2 * (Fintype.card (DyadicTorus k) / (floor N * h)) := by
  classical
  exact smooth_variance_le hO hb hf hab hβ hs hs1 hh hh1 _ (dyadic_step_ne_zero k) hK

omit hh in
theorem dyadic_density_variance_le (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (z : QuantumFieldTheory.SpinField.Critical.Charge.Disc a b) :
    covariance (dyadicAction β a b k s h) (fun σ => ∑ x, density hab z (σ (.inl x)))
        (fun σ => ∑ x, density hab z (σ (.inl x))) ≤
      (3 * Real.exp 1 ^ 2) ^ 2 * (Fintype.card (DyadicTorus k) / (floor N * h)) := by
  classical
  exact density_variance_le hab hβ hs hs1 hh hh1 _ (dyadic_step_ne_zero k) z

/-! ### Item 5 -/

section Look

variable (S : Finset (Vertex (DyadicTorus k))) (σ : Vertex (DyadicTorus k) → Spin N)

theorem dyadic_look_nonneg (v : Vertex (DyadicTorus k)) :
    0 ≤ look hab (dyadicAction β a b k s h) (coordinate v a) S σ := by
  rw [dyadicAction, pendantAction_eq]
  exact look_first_nonneg (easy_pendant hab hβ hs hh) _ _ S σ v

theorem dyadic_look_split_nonneg (v w : Vertex (DyadicTorus k)) :
    0 ≤ look hab (dyadicAction β a b k s h)
      (fun η => (η v).val a * (η w).val a - (η v).val b * (η w).val b) S σ := by
  rw [dyadicAction, pendantAction_eq]
  exact look_split_nonneg (easy_pendant hab hβ hs hh) _ _ S σ v w

theorem dyadic_look_pow_four_le (v : Vertex (DyadicTorus k)) :
    look hab (dyadicAction β a b k s h) (coordinate v a) S σ ^ 4 ≤
      look hab (dyadicAction β a b k s h) (fun η => (η v).val a ^ 2 - (η v).val b ^ 2) S σ := by
  rw [dyadicAction, pendantAction_eq]
  exact look_pow_four_le (easy_pendant hab hβ hs hh) _ _ S σ v

theorem dyadic_look_ward (v : Vertex (DyadicTorus k)) :
    h * ∑ y, look hab (dyadicAction β a b k s h)
        (fun η => (η v).val b * (η (.inr y)).val b) S σ =
      look hab (dyadicAction β a b k s h) (coordinate v a) S σ := by
  rw [dyadicAction, pendantAction_eq]
  refine Eq.trans ?_ (look_ward (easy_pendant hab hβ hs hh) _ _ S σ v)
  rw [Fintype.sum_sum_type]
  simp only [load, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.mul_sum]

theorem dyadic_look_covariance_le {f g : Vertex (DyadicTorus k) → ℝ} (hc : c ≠ b)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    |look hab (dyadicAction β a b k s h) (fun η => projection f c η * projection g c η) S σ -
      look hab (dyadicAction β a b k s h) (projection f c) S σ *
        look hab (dyadicAction β a b k s h) (projection g c) S σ| ≤
      look hab (dyadicAction β a b k s h) (fun η => projection f b η * projection g b η) S σ := by
  rw [dyadicAction, pendantAction_eq]
  exact look_covariance_le (easy_pendant hab hβ hs hh) _ _ S σ hc hf hg

/-- The defect inequality. -/
theorem dyadic_look_defect (hca : c ≠ a) (hcb : c ≠ b) (v : Vertex (DyadicTorus k)) :
    look hab (dyadicAction β a b k s h) (fun η => coordinate v a η * coordinate v c η) S σ ^ 2 ≤
      2 * look hab (dyadicAction β a b k s h) (coordinate v a) S σ ^ 2 *
        (look hab (dyadicAction β a b k s h) (fun η => (η v).val b ^ 2 - (η v).val c ^ 2) S σ +
          2 * look hab (dyadicAction β a b k s h) (coordinate v c) S σ ^ 2) := by
  rw [dyadicAction, pendantAction_eq]
  exact (look_minor (easy_pendant hab hβ hs hh) _ _ S σ hca hcb v).1

/-- The second factor of the defect inequality is between zero and one. -/
theorem dyadic_look_factor (hca : c ≠ a) (hcb : c ≠ b) (v : Vertex (DyadicTorus k)) :
    look hab (dyadicAction β a b k s h) (fun η => (η v).val b ^ 2 - (η v).val c ^ 2) S σ +
        2 * look hab (dyadicAction β a b k s h) (coordinate v c) S σ ^ 2 ∈ Set.Icc (0:ℝ) 1 := by
  rw [dyadicAction, pendantAction_eq]
  exact look_factor (easy_pendant hab hβ hs hh) _ _ S σ hca hcb v

end Look

/-! ### Item 6 -/

omit hβ in
theorem dyadic_look_attach (hs1 : s ≤ 1) (hh1 : h ≤ 1) {S : Finset (Vertex (DyadicTorus k))}
    {x : DyadicTorus k} (hx : .inr x ∉ S) (c : Fin N) (σ : Vertex (DyadicTorus k) → Spin N) :
    |look hab (dyadicAction β a b k s h) (coordinate (.inr x) c) S σ -
      response N * look hab (dyadicAction β a b k s h) (coordinate (.inl x) c) S σ| ≤
        2 * Real.exp 4 * (h + s) :=
  look_attach hab hs hs1 hh hh1 _ hx c σ

omit hβ in
theorem dyadic_mean_attach (hs1 : s ≤ 1) (hh1 : h ≤ 1) (x : DyadicTorus k) (c : Fin N) :
    |mean (dyadicAction β a b k s h) (coordinate (.inr x) c) -
      response N * mean (dyadicAction β a b k s h) (coordinate (.inl x) c)| ≤
        2 * Real.exp 4 * (h + s) := by
  classical
  exact mean_attach hab hs hs1 hh hh1 _ x c

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
