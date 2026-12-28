module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Exponential

/-!
# Products of readings are limits of exponentials

The difference quotients of exponentials of single readings converge to the
readings. Their product expands into exponentials of partial sums, so a
function orthogonal to all exponentials is orthogonal to all products.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Law (memLp_exp memLp_power inner_toLp)

variable {μ : FieldLaw 2} {U : Set (Point 2)} {a : Block}


theorem exponential_memLp (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) (s : Fin a.n → ℝ) :
    MemLp (fun ω => Real.exp (ω (blend a s))) 2 μ.toMeasure :=
  (memLp_exp hm (blend_support ha s).1).mono' (continuous_eval_const _).rexp.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr (le_abs_self _))

/-- The exponential of a combination of the readings of a block. -/
@[expose] def exponential (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) (s : Fin a.n → ℝ) :
    Space μ := (exponential_memLp hm ha s).toLp _

theorem exponential_ae (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) (s : Fin a.n → ℝ) :
    ⇑(exponential hm ha s) =ᵐ[μ.toMeasure] fun ω => Real.exp (ω (blend a s)) :=
  (exponential_memLp hm ha s).coeFn_toLp

theorem exponential_mem (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) (s : Fin a.n → ℝ) :
    exponential hm ha s ∈ regionSpace hm.products U := by
  have he : (fun ω : Field 2 => Real.exp (ω (blend a s))) = fun ω =>
      (fun x : Fin a.n → ℝ => Real.exp (∑ k, s k * x k)) fun k => ω (a.tests k) :=
    funext fun ω => by rw [blend_eval]
  have hp := exponential_memLp hm ha s
  rw [he] at hp
  have h := table_mem hm ha (by fun_prop : Measurable fun x : Fin a.n → ℝ => Real.exp (∑ k, s k * x k)) hp
  convert h using 1
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => congrFun he ω)

/-- The difference quotient of an exponential is bounded by a larger exponential. -/
theorem quotient_bound {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (x : ℝ) :
    |s⁻¹ * (Real.exp (s * x) - 1)| ≤ Real.exp (2 * |x|) := by
  have h₁ : |Real.exp (s * x) - 1| ≤ s * |x| * Real.exp |x| := by
    have hsx : |s * x| = s * |x| := by rw [abs_mul, abs_of_pos hs]
    have h₂ : |s * x| ≤ |x| := hsx.trans_le (mul_le_of_le_one_left (abs_nonneg x) hs₁)
    have h₃ : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    rw [← hsx]
    rcases le_total 0 (s * x) with h | h
    · rw [abs_of_nonneg (by linarith only [Real.add_one_le_exp (s * x), h])]
      have h₄ := Real.add_one_le_exp (-(s * x))
      have h₅ : Real.exp (s * x) * Real.exp (-(s * x)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h₆ := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (s * x)).le
      have h₇ : Real.exp (s * x) ≤ Real.exp |x| := Real.exp_le_exp.mpr ((le_abs_self _).trans h₂)
      rw [abs_of_nonneg h]
      nlinarith only [h₅, h₆, mul_le_mul_of_nonneg_left h₇ h]
    · rw [abs_of_nonpos (by linarith only [Real.exp_le_one_iff.mpr h]), abs_of_nonpos h]
      have h₄ := Real.add_one_le_exp (s * x)
      nlinarith only [h₄, mul_le_mul_of_nonneg_left h₃ (neg_nonneg.mpr h)]
  rw [abs_mul, abs_inv, abs_of_pos hs]
  calc
    _ ≤ s⁻¹ * (s * |x| * Real.exp |x|) := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hs.le)
    _ = |x| * Real.exp |x| := by field_simp
    _ ≤ Real.exp |x| * Real.exp |x| := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp |x|]
    _ = Real.exp (2 * |x|) := by rw [← Real.exp_add, two_mul]

/-- The exponential of a sum is dominated by the exponentials of the multiples of its terms. -/
theorem exp_sum_le {n : ℕ} (x : Fin n → ℝ) :
    Real.exp (∑ k, 2 * |x k|) ≤ 1 + ∑ k, Real.exp |2 * n * x k| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|) Finset.univ_nonempty
  have h₁ : ∑ k, 2 * |x k| ≤ |2 * n * x j| := by
    refine (Finset.sum_le_card_nsmul _ _ (2 * |x j|) fun k hk => by linarith only [hj k hk]).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))]
    ring
  have h₂ := Finset.single_le_sum (f := fun k => Real.exp |2 * n * x k|)
    (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  linarith only [Real.exp_le_exp.mpr h₁, h₂]

/-- A function orthogonal to the exponentials is orthogonal to the product. -/
theorem product_orthogonal (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) {u : Space μ}
    (hu : ∀ s, ⟪u,exponential hm ha s⟫ = 0) :
    (∫ ω, u ω * ∏ k, ω (a.tests k) ∂μ.toMeasure) = 0 := by
  classical
  let g (s : ℝ) (ω : Field 2) : ℝ := ∏ k, s⁻¹ * (Real.exp (s * ω (a.tests k)) - 1)
  have hexp (s : Fin a.n → ℝ) : Integrable (fun ω => u ω * Real.exp (ω (blend a s))) μ.toMeasure :=
    (Lp.memLp u).integrable_mul (exponential_memLp hm ha s)
  have hzero (s : ℝ) : ∫ ω, u ω * g s ω ∂μ.toMeasure = 0 := by
    let b (A : Finset (Fin a.n)) : Fin a.n → ℝ := fun k => if k ∈ A then s else 0
    let d (A : Finset (Fin a.n)) : ℝ := s⁻¹ ^ a.n * ∏ _k ∈ Finset.univ \ A, (-1 : ℝ)
    have he (ω : Field 2) : u ω * g s ω =
        ∑ A ∈ Finset.univ.powerset, d A * (u ω * Real.exp (ω (blend a (b A)))) := by
      have hprod : g s ω = s⁻¹ ^ a.n * ∏ k, (Real.exp (s * ω (a.tests k)) + -1) := by
        simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sub_eq_add_neg]
      rw [hprod, Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hA : ω (blend a (b A)) = ∑ k ∈ A, s * ω (a.tests k) := by
        rw [blend_eval]
        simp only [b, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hA, Real.exp_sum]
      simp only [d]
      ring
    simp_rw [he]
    rw [integral_finsetSum _ fun A _ => (hexp (b A)).const_mul (d A)]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [integral_const_mul, ← inner_toLp u (exponential_memLp hm ha (b A))]
    exact (congrArg (d A * ·) (hu (b A))).trans (mul_zero _)
  let B (ω : Field 2) : ℝ := |u ω| * (1 + ∑ k, Real.exp |ω (blend a (Pi.single k (2 * a.n)))|)
  have hB : Integrable B μ.toMeasure := by
    have h₁ : MemLp (fun ω : Field 2 => 1 + ∑ k, Real.exp |ω (blend a (Pi.single k (2 * a.n)))|) 2
        μ.toMeasure :=
      (memLp_const 1).add (memLp_finsetSum _ fun k _ => memLp_exp hm (blend_support ha _).1)
    exact (Lp.memLp u).abs.integrable_mul h₁
  have hsingle (k : Fin a.n) (ω : Field 2) :
      ω (blend a (Pi.single k (2 * a.n))) = 2 * a.n * ω (a.tests k) := by
    rw [blend_eval, Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      fun h => (h (Finset.mem_univ k)).elim, Pi.single_eq_same]
  have hlim : Tendsto (fun s : ℝ => ∫ ω, u ω * g s ω ∂μ.toMeasure) (𝓝[>] 0)
      (𝓝 (∫ ω, u ω * ∏ k, ω (a.tests k) ∂μ.toMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · refine Eventually.of_forall fun s => (Lp.aestronglyMeasurable u).mul ?_
      exact (continuous_finsetProd _ fun k _ => continuous_const.mul
        ((continuous_const.mul (continuous_eval_const (a.tests k))).rexp.sub continuous_const)).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
      refine Eventually.of_forall fun ω => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ =>
        quotient_bound hs.1 hs.2 (ω (a.tests k))).trans ?_
      rw [← Real.exp_sum]
      simp_rw [hsingle]
      exact exp_sum_le fun k => ω (a.tests k)
    · refine Eventually.of_forall fun ω => Tendsto.const_mul _ (tendsto_finsetProd _ fun k _ => ?_)
      have hd : HasDerivAt (fun s : ℝ => Real.exp (s * ω (a.tests k))) (ω (a.tests k)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (ω (a.tests k))).exp
        simpa using this
      have := hd.tendsto_slope_zero_right
      simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul] using this
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (hzero s).symm) hlim |>.symm

/-- A product of readings lies in the closed span of its exponentials. -/
theorem raw_exponential (hm : Scaling.FirstZero.RegularLaw μ) (ha : Within U a) :
    raw hm.products a ∈ (Submodule.span ℝ (Set.range (exponential hm ha))).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (product_orthogonal hm ha (u := u) fun s => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨s, rfl⟩))
  filter_upwards [Law.product_ae hm.products a.tests] with ω h₁
  rw [show (raw hm.products a) ω = ∏ k, ω (a.tests k) from h₁, Real.inner_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
