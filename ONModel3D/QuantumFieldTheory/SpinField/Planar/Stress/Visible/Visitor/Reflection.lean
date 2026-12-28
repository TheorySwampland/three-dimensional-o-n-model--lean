module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Point

/-!
# The reflected estimate for a tested inner preparation

Cauchy–Schwarz is applied at fixed stress positions. Only the reflected
square of the inner preparation needs a growth estimate. All dependence
on the external linear combination remains in its magnetic Gram form.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open Sphere (Reading PlaneWord planePair planeNorm PlaneBound)

variable {K : Kernel 2} {Δ R ρ p : ℝ} {F : Reading} {Z : Mixed} {J : Remote} {k : ℕ}

/-- Pointwise inputs before shell integration. The reflected square
`S` is independent of the external magnetic linear combination. -/
def Reflected (K : Kernel 2) (p : ℝ) (Z : Mixed) (k : ℕ) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
    ∀ bs : List (Point 2), bs.length = k →
      (∀ a : PlaneWord ρ, ContinuousOn (fun u => Z bs ρ u a.length a.label a.point)
        (shell bs.length)) ∧
      ∀ u ∈ shell bs.length, ∃ S : ℝ, 0 ≤ S ∧
        S ≤ C * ρ ^ (-2 * (p + 3*(k:ℝ))) * size bs ^ 2 ∧
        ∀ {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ),
          (∑ i, w i * Z bs ρ u (a i).length (a i).label (a i).point) ^ 2 ≤
            S * (∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j))

theorem root_bound {C a g S b q : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hb : 0 ≤ b) (hs : 0 ≤ S) (he : S ≤ C * ρ ^ (-2*q) * b ^ 2)
    (ha : a ^ 2 ≤ S * g) :
    |a| ≤ Real.sqrt C * ρ ^ (-q) * (b * Real.sqrt g) := by
  have hg : g ≤ Real.sqrt g ^ 2 := by
    rcases le_total 0 g with h|h
    · exact (Real.sq_sqrt h).ge
    · exact h.trans (sq_nonneg _)
  have hr : (ρ ^ (-q)) ^ (2:ℕ) = ρ ^ (-2*q) := by
    rw [← Real.rpow_mul_natCast hρ.le]
    push_cast
    ring_nf
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hC.le, hr, mul_pow]
  exact ha.trans ((mul_le_mul_of_nonneg_left hg hs).trans
    ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)))

theorem Ward.combination (h : Ward Δ R F Z J) (hρ : 0 < ρ) (hR : ρ < R)
    (bs : List (Point 2))
    (hc : ∀ a : PlaneWord ρ,
      ContinuousOn (fun u => Z bs ρ u a.length a.label a.point) (shell bs.length))
    {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    |∑ i, w i * actions Δ bs (F (a i).length (a i).label) (a i).point| =
    ρ ^ (4*bs.length) * |∫ u in shell bs.length,
        ∑ i, w i * Z bs ρ u (a i).length (a i).label (a i).point| := by
  let g := fun i u => Z bs ρ u (a i).length (a i).label (a i).point
  have hi (i) : IntegrableOn (fun u => w i * g i u) (shell bs.length) :=
    ((hc (a i)).integrableOn_compact (compact_shell _)).const_mul _
  have he : (∑ i, w i * actions Δ bs (F (a i).length (a i).label) (a i).point) =
      (-1:ℝ)^bs.length * (ρ ^ (4*bs.length) *
        ∫ u in shell bs.length, ∑ i, w i * g i u) := by
    rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.iterate bs hρ hR _ (plane_exterior hρ (a i)), integral_const_mul]
    unfold prepare g
    ring
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (pow_pos hρ _)]

/-- Formula (8) for arbitrary special conformal directions and an
arbitrary finite combination of external magnetic words. -/
theorem Ward.plane_estimate (h : Ward Δ R F Z J) (hr : Reflected K p Z k) :
    ∃ C R' : ℝ, 0 < C ∧ 0 < R' ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R' →
      ∀ bs : List (Point 2), bs.length = k →
      ∀ {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ),
        |∑ i, w i * actions Δ bs (F (a i).length (a i).label) (a i).point| ≤
          C * ρ ^ ((k:ℝ) - p) * (size bs * planeNorm K ρ a w) := by
  obtain ⟨C,r,hC,hr,hb⟩ := hr
  have hm : 0 ≤ volume.real (shell k) := measureReal_nonneg
  refine ⟨Real.sqrt C * (volume.real (shell k) + 1),min R r,by positivity,
    lt_min h.positive hr,?_⟩
  intro ρ hρ hρ' bs hbs ι _ a w
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hρ'
  obtain ⟨hc,hs⟩ := hb ρ hρ h₂ bs hbs
  subst k
  rw [h.combination hρ h₁ bs hc]
  apply scale_bound hρ (Real.sqrt_pos.mpr hC) (mul_nonneg (size_nonneg _) (Real.sqrt_nonneg _))
  intro u hu
  obtain ⟨S,hS,he,hm'⟩ := hs u hu
  exact root_bound hC hρ (size_nonneg bs) hS he (hm' a w)

theorem Ward.plane_bound (h : Ward Δ R F Z J) (hr : Reflected K p Z k) (j : Fin 3) :
    PlaneBound K p k (fun m l => power Δ j k (F m l)) := by
  obtain ⟨C,r,hC,hr,hb⟩ := h.plane_estimate hr
  refine ⟨C,r,hC,hr,?_⟩
  intro ρ hρ hρ' ι _ a w
  simpa only [actions_axis, size_axis, one_mul] using
    hb ρ hρ hρ' (List.replicate k (axis j)) (List.length_replicate ..) a w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
