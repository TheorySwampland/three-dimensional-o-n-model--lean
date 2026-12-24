module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Below
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Fold
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Weights
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeGradient
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialField

/-! The bond weights of the first variation of the half energy along a smooth angle.
In the square norm they are close to a smooth vector test, the gradient of the
angle cut off below the plane, continuity/orbit-score.md, section 3, (5) and (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (difference)
open Joint (Compact grad dot bondPoint bondWeight slope sampleNorm sampleEnergy angle)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint sampleConstant sampleConstant_pos)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {r : Scale} {b : RealTest} {ε : ℝ}

/-- The size of a single weight. -/
def tick (r : Scale) : ℝ := r.val ^ (-(3:ℝ)/2)

theorem tick_pos (r : Scale) : 0 < tick r := Real.rpow_pos_of_pos r.property _

theorem tick_sq (r : Scale) : tick r ^ 2 = (r.val⁻¹) ^ 3 := Joint.scale_sq r

theorem tick_cube (r : Scale) : tick r ^ 2 * r.val ^ 3 = 1 := Joint.rpow_scale_sq r

theorem tendsto_tick : Tendsto tick atTop (𝓝 0) := Joint.tendsto_scale

theorem bondWeight_eq (r : Scale) (u : Fin 3 → RealTest) (p : LatticeBond) :
    bondWeight r u p = tick r * u p.2 (bondPoint r p.2 p.1) := rfl

theorem bondWeight_sub (r : Scale) (u v : Fin 3 → RealTest) (p : LatticeBond) :
    bondWeight r (u - v) p = bondWeight r u p - bondWeight r v p := by
  simp only [bondWeight_eq, Pi.sub_apply, sub_apply, mul_sub]

/-- A sum over bonds is at most the sum over all directions at the sites met. -/
theorem sum_bond_le (P : Finset LatticeBond) {F : LatticeBond → ℝ} (hF : ∀ p, 0 ≤ F p) :
    ∑ p ∈ P, F p ≤ ∑ i, ∑ x ∈ P.image Prod.fst, F (x, i) := by
  rw [← Finset.sum_product_right']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hF p
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩

theorem sum_sq_weight_le (hr : 1 ≤ r.val) (u : Fin 3 → RealTest) (P : Finset LatticeBond) :
    ∑ p ∈ P, bondWeight r u p ^ 2 ≤ 17 * sampleConstant * ∑ i, sampleNorm (u i) ^ 2 := by
  refine (sum_bond_le P fun p => sq_nonneg _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (Joint.sum_sq_bond_le hr i (u i) (P.image Prod.fst))
    (sq_nonneg (tick r))
  simp only [bondWeight_eq, mul_pow, ← Finset.mul_sum]
  refine h.trans (le_of_eq ?_)
  linear_combination 17 * sampleConstant * sampleNorm (u i) ^ 2 * tick_cube r

theorem sum_abs_weight_le (hr : 1 ≤ r.val) (u : Fin 3 → RealTest) (P : Finset LatticeBond) :
    tick r * ∑ p ∈ P, |bondWeight r u p| ≤ 17 * sampleConstant * ∑ i, sampleNorm (u i) := by
  have ht := (tick_pos r).le
  refine (mul_le_mul_of_nonneg_left (sum_bond_le P fun p => abs_nonneg _) ht).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Joint.sum_abs_sample_le hr (Joint.bondTest r i (u i)) (P.image Prod.fst)
  have h2 : sampleConstant * r.val ^ 3 * sampleNorm (Joint.bondTest r i (u i)) ≤
      sampleConstant * r.val ^ 3 * (17 * sampleNorm (u i)) :=
    mul_le_mul_of_nonneg_left (Joint.sampleNorm_bondTest_le hr i (u i))
      (mul_nonneg sampleConstant_pos.le (pow_nonneg r.property.le 3))
  simp only [Joint.bondTest_sample] at h1
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg (tick r))
  simp only [bondWeight_eq, abs_mul, abs_of_pos (tick_pos r), ← Finset.mul_sum]
  rw [← mul_assoc, ← sq]
  refine h3.trans (le_of_eq ?_)
  linear_combination 17 * sampleConstant * sampleNorm (u i) * tick_cube r

theorem abs_weight_le (r : Scale) (u : Fin 3 → RealTest) (p : LatticeBond) :
    |bondWeight r u p| ≤ tick r * ∑ i, sampleNorm (u i) := by
  rw [bondWeight_eq, abs_mul, abs_of_pos (tick_pos r)]
  refine mul_le_mul_of_nonneg_left ((Joint.abs_le_sampleNorm _ _).trans ?_) (tick_pos r).le
  exact Finset.single_le_sum (f := fun i => sampleNorm (u i)) (fun i _ => apply_nonneg _ _)
    (Finset.mem_univ p.2)

theorem sum_sq_weight_le_energy (r : Scale) (u : Fin 3 → RealTest) (P : Finset LatticeBond) :
    ∑ p ∈ P, bondWeight r u p ^ 2 ≤ sampleEnergy r u := by
  refine (sum_bond_le P fun p => sq_nonneg _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h (x : Site) : bondWeight r u (x, i) ^ 2 =
      (r.val⁻¹) ^ 3 * testMul (u i) (u i) (bondPoint r i x) := by
    rw [bondWeight_eq, mul_pow, tick_sq, testMul_apply, sq (u _ _)]
  simp only [h]
  refine Summable.sum_le_tsum _ (fun x _ => ?_) ((Joint.summable_abs_bond r i _).of_abs.mul_left _)
  rw [← h]
  exact sq_nonneg _

/-- The difference quotients of a smooth angle are uniformly bounded. -/
theorem exists_slope_bound (b : RealTest) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : Scale in atTop,
    ∑ i, sampleNorm (slope r b i) ≤ L := by
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (Joint.continuous_sampleNorm.tendsto _).comp (Joint.tendsto_slope b i)
  have h0 : 0 ≤ ∑ i, sampleNorm (axisDerivative i b) := Finset.sum_nonneg fun i _ => apply_nonneg _ _
  exact ⟨_, by linarith, h.eventually (eventually_le_nhds (lt_add_one _))⟩

/-- The weight of the lower side times the difference quotient of the angle. -/
def halfWeight (r : Scale) (b : RealTest) (p : LatticeBond) : ℝ := share p * bondWeight r (slope r b) p

theorem difference_angle (r : Scale) (hb : HasCompactSupport (⇑b)) (p : LatticeBond) :
    difference (angle r b hb) p = -bondWeight r (slope r b) p := by
  rw [bondWeight, Joint.slope_bond, difference, Joint.angle_apply, target, Joint.angle_apply,
    ← Joint.rpow_three_half]
  ring

theorem abs_halfWeight_le (r : Scale) (b : RealTest) (p : LatticeBond) :
    |halfWeight r b p| ≤ |bondWeight r (slope r b) p| := by
  rw [halfWeight, abs_mul, abs_of_nonneg (share_nonneg p)]
  exact mul_le_of_le_one_left (abs_nonneg _) (share_le_one p)

theorem bondPoint_height (r : Scale) (p : LatticeBond) :
    bondPoint r p.2 p.1 0 = (2 * r.val)⁻¹ * (bondHeight p : ℝ) := by
  have hr := r.property.ne'
  rw [bondPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, bondHeight, samplePoint]
  by_cases h : p.2 = 0
  · simp only [h, ite_true]
    push_cast
    field_simp
  · simp only [h, Ne.symm h, ite_false]
    push_cast
    field_simp

/-- The sharp share and the smooth step differ in a thin layer only. -/
theorem abs_share_sub_le (hε : 0 < ε) (r : Scale) (p : LatticeBond) :
    |share p - below ε (bondPoint r p.2 p.1 0)| ≤ strip ε (bondPoint r p.2 p.1 0) := by
  have h := bondPoint_height r p
  have hr : 0 < (2 * r.val)⁻¹ := inv_pos.mpr (mul_pos two_pos r.property)
  set t := bondPoint r p.2 p.1 0
  have hs := strip_mem hε t
  rcases lt_trichotomy (bondHeight p) 0 with h1 | h1 | h1
  · have ht : t ≤ 0 := by
      rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (by exact_mod_cast h1.le)
    have h2 : strip ε t = 1 - below ε t := by
      rw [strip, below_zero hε (by linarith : -ε ≤ -t), sub_zero]
    rw [share, ite_eq_left h1, ← h2, abs_of_nonneg hs.1]
  · have ht : t = 0 := by rw [h, h1, Int.cast_zero, mul_zero]
    rw [share, ite_eq_right (by omega), ite_eq_left h1, ht, below_zero hε (by linarith),
      strip_one hε (by rw [abs_zero]; exact hε.le)]
    norm_num
  · have ht : 0 ≤ t := by
      rw [h]
      exact mul_nonneg hr.le (by exact_mod_cast h1.le)
    rw [share, ite_eq_right (by omega), ite_eq_right (by omega), below_zero hε (by linarith), sub_self,
      abs_zero]
    exact hs.1

/-- The weights of the lower side are close to a smooth test cut off below the plane. -/
theorem halfWeight_near (hb : HasCompactSupport (⇑b)) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r : Scale in atTop, ∀ P : Finset LatticeBond,
      ∑ p ∈ P, (halfWeight r b p - bondWeight r (cutField (below η) (grad b)) p) ^ 2 ≤ ε := by
  have hg := Joint.compact_grad hb
  filter_upwards [self_mem_nhdsWithin, (tendsto_dot_strip hg).eventually
    (gt_mem_nhds (show 0 < ε / 4 by positivity))] with η hη h1
  have h2 : Tendsto (fun r => 17 * sampleConstant * ∑ i, sampleNorm ((slope r b - grad b) i) ^ 2)
      atTop (𝓝 0) := by
    have h := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      (Joint.tendsto_slope_norm b i).pow 2).const_mul (17 * sampleConstant)
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at h
    exact h
  filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : Scale),
    (Joint.tendsto_sampleEnergy _).eventually (gt_mem_nhds h1),
    h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with r hr h3 h4 P
  have h5 := (sum_sq_weight_le hr (slope r b - grad b) P).trans h4.le
  have h6 := (sum_sq_weight_le_energy r (cutField (strip η) (grad b)) P).trans h3.le
  have h7 : ∑ p ∈ P, (halfWeight r b p - bondWeight r (cutField (below η) (grad b)) p) ^ 2 ≤
      ∑ p ∈ P, (2 * bondWeight r (slope r b - grad b) p ^ 2 +
        2 * bondWeight r (cutField (strip η) (grad b)) p ^ 2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    let t := bondPoint r p.2 p.1 0
    let G := bondWeight r (grad b) p
    let D := bondWeight r (slope r b - grad b) p
    have e1 (φ : ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
        bondWeight r (cutField φ (grad b)) p = φ t * G := by
      change tick r * cut φ (grad b p.2) (bondPoint r p.2 p.1) = φ t * (tick r * _)
      rw [cut_apply hφ (hg p.2)]
      ring
    have e2 : halfWeight r b p - below η t * G = share p * D + (share p - below η t) * G := by
      change share p * bondWeight r (slope r b) p - _ = share p * D + _
      simp only [D, bondWeight_sub, G]
      ring
    rw [e1 _ (contDiff_below η), e1 _ (contDiff_strip η), e2]
    have e3 : (share p * D) ^ 2 ≤ D ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg D) (pow_le_one₀ (share_nonneg p) (share_le_one p))
    have e4 : ((share p - below η t) * G) ^ 2 ≤ (strip η t * G) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg G)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_share_sub_le hη r p) 2
    nlinarith [sq_nonneg (share p * D - (share p - below η t) * G)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h7
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
