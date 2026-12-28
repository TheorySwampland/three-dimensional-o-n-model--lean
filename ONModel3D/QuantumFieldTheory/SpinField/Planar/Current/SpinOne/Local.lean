module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Jet

/-!
# Local radial inequality for an odd shell

The square of the divergence of the first angular jet is nonnegative.
The special conformal generator lowers the shell with a factor of the
squared radius. Together they bound the radial rate from below by
twice the jet mass plus the excess of its tangent part.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry Stress.Shear.Angle
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F U D : Point 2 → E} {P K : Fin 3 → Point 2 → E} {r : ℝ}

/-- The full square of the jet. -/
def mass (U : Point 2 → E) : ℝ := ∑ i, ‖jet U i‖ ^ 2

/-- The excess of the two tangent squares over the square at the pole. -/
def loss (U : Point 2 → E) : ℝ :=
  2 * (‖first U (e 0) (e 1)‖ ^ 2 - ‖U (e 0)‖ ^ 2)

def rate (U D : Point 2 → E) : ℝ := ∑ i, ⟪jet U i, jet D i⟫

def cost (P : Fin 3 → Point 2 → E) : ℝ := ∑ i, ∑ j, ‖jet (P i) j‖ ^ 2

private def exchanged (K : Fin 3 → Point 2 → E) : ℝ :=
  ∑ i, ∑ j, ⟪jet (K j) i, jet (K i) j⟫

theorem mass_nonneg (U : Point 2 → E) : 0 ≤ mass U :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_nonneg (P : Fin 3 → Point 2 → E) : 0 ≤ cost P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The value at the pole is one component of the jet. -/
theorem pole_le_mass (U : Point 2 → E) : ‖U (e 0)‖ ^ 2 ≤ mass U :=
  Finset.single_le_sum (f := fun i => ‖jet U i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (0 : Fin 3))

theorem mass_loss (hf : Regular U) (hi : Isotropic U) :
    2 * mass U + loss U = 6 * ‖first U (e 0) (e 1)‖ ^ 2 := by
  have he := hi.first_sq hf (pair_e (show (0 : Fin 3) ≠ 2 by decide))
    (pair_e (show (0 : Fin 3) ≠ 1 by decide))
  simp only [mass, loss, Fin.sum_univ_three, jet_zero, jet_one, jet_two, he]
  ring

/-- Antisymmetry under inversion of the direction. -/
def Odd (F : Point 2 → E) : Prop :=
  ∀ x, radius x = 1 → F (-x) = -F x

/-- An odd isotropic curve moves at least as fast as its norm. -/
theorem pole_le_tangent (hf : Regular F) (hi : Isotropic F) (ho : Odd F) :
    ‖F (e 0)‖ ≤ ‖first F (e 0) (e 1)‖ := by
  have ha := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have h := norm_le_speed (hi.stationary ha) (fun t => by
    simp only [Function.comp_apply, arc_period, ho _ (ha.rotated t).left]) (hf.has_first ha)
  rwa [Function.comp_apply, arc_zero] at h

theorem loss_nonneg (hf : Regular U) (hi : Isotropic U) (ho : Odd U) : 0 ≤ loss U := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (pole_le_tangent hf hi ho) 2
  unfold loss
  linarith only [h]

theorem cost_eq (hg : Gram U D P K) : cost P = 6 * rate U D + cost K := by
  have he (i j : Fin 3) := gram_jet hg i i j j
  simp only [rhs, jet_twist_self, inner_zero_right, ↓reduceIte, real_inner_self_eq_norm_sq] at he
  simp only [cost, rate, Fin.sum_univ_three, he]
  ring

private theorem exchanged_le (K : Fin 3 → Point 2 → E) : exchanged K ≤ cost K := by
  have h : 2 * exchanged K ≤ cost K + cost K := by
    unfold exchanged cost
    conv_rhs => lhs; rw [Finset.sum_comm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hn := sq_nonneg ‖jet (K j) i - jet (K i) j‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn]
  linarith only [h]

private theorem divergence (hg : Gram U D P K) (hi : Isotropic U) :
    ‖∑ i, jet (P i) i‖ ^ 2 =
      exchanged K + 2 * rate U D - 12 * ‖first U (e 0) (e 1)‖ ^ 2 := by
  have hr := rotation_jet hg.regular hi hg.skew
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, gram_jet hg, rhs]
  norm_num [exchanged, rate, Fin.sum_univ_three] at hr ⊢
  linarith only [hr]

theorem divergence_bound (hg : Gram U D P K) (hi : Isotropic U) :
    2 * (2 * mass U + loss U) ≤ 2 * rate U D + cost K := by
  have hd := divergence hg hi
  rw [mass_loss hg.regular hi]
  linarith only [hd, exchanged_le K, sq_nonneg ‖∑ i, jet (P i) i‖]

private theorem mixed_term (x y : E) :
    ‖x + (2 : ℝ) • y‖ ^ 2 ≤ 9 * ‖x‖ ^ 2 + 9 / 2 * ‖y‖ ^ 2 := by
  have hn := sq_nonneg ‖(4 : ℝ) • x - y‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow] at hn
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow]
  norm_num at hn ⊢
  linarith only [hn]

private theorem smul_square (r : ℝ) (x : E) :
    ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem tangent_estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i))
    {a b : Fin 3} (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b) :
    ‖first (K 0) (e 0) (e a)‖ ^ 2 + ‖first (K a) (e 0) (e a)‖ ^ 2 +
      ‖first (K b) (e 0) (e a)‖ ^ 2 ≤ r ^ 4 * (
        9 * ‖first (P 0) (e 0) (e a)‖ ^ 2 + 9 * ‖first (P a) (e 0) (e a)‖ ^ 2 +
        ‖first (P b) (e 0) (e a)‖ ^ 2 + 9 / 2 * (‖P 0 (e 0)‖ ^ 2 + ‖P a (e 0)‖ ^ 2)) := by
  rw [(hl.north_deriv hp ha).1, (hl.side_deriv hp ha).1,
    (hl.perp_deriv hp ha hb hab).1, smul_square, smul_square, smul_square,
    neg_sq, ← mul_add, ← mul_add, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ r ^ 4 by positivity)
  have hx := mixed_term (first (P 0) (e 0) (e a)) (P a (e 0))
  have hy := mixed_term (first (P a) (e 0) (e a)) (-P 0 (e 0))
  rw [norm_neg, smul_neg, ← sub_eq_add_neg, norm_sub_rev] at hy
  linarith only [hx, hy]

theorem lowering_estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i)) :
    cost K ≤ 10 * r ^ 4 * cost P := by
  have h₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (0 : Fin 3) ≠ 2 := by decide
  have h := add_le_add (tangent_estimate hl hp h₁ h₂ (by decide))
    (tangent_estimate hl hp h₂ h₁ (by decide))
  simp only [cost, Fin.sum_univ_three, jet_zero, jet_one, jet_two, hl.north, hl.side h₁,
    hl.side h₂, smul_square, norm_neg]
  refine le_trans (le_of_eq ?_) ((add_le_add_right h
    (r ^ 4 * (‖P 0 (e 0)‖ ^ 2 + ‖P 1 (e 0)‖ ^ 2 + ‖P 2 (e 0)‖ ^ 2))).trans ?_)
  · ring
  · apply sub_nonneg.mp
    ring_nf
    positivity

private theorem eliminate {t v k s n : ℝ} (ht' : t ≤ 1 / 10)
    (h₁ : v = 6 * s + k) (h₂ : 2 * n ≤ 2 * s + k) (h₃ : k ≤ 10 * t * v) :
    (1 - 10 * t) * n ≤ (1 + 20 * t) * s := by
  rw [h₁] at h₃
  linarith only [h₃, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1 - 10 * t by linarith only [ht'])]

/-- Finite-width form of the lower bound two for the radial energy. -/
theorem local_bound (hg : Gram U D P K) (hi : Isotropic U) (hl : Lowering P K r)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    (1 - 10 * r ^ 4) * (2 * mass U + loss U) ≤ (1 + 20 * r ^ 4) * rate U D :=
  eliminate ((pow_le_pow_left₀ hr.le hr' 4).trans (by norm_num))
    (cost_eq hg) (divergence_bound hg hi) (lowering_estimate hl hg.translate)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
