module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Visible
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Radius
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space

/-! The average over the hidden signs takes polynomials to visible polynomials
without raising the degree, and defines a closed subspace of readings,
center-kernel/projection.md, lines 160–175, in the variant of
uniform-phase-diagram/center/sign.md, lines 116–121. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside radius ev_add ev_sub ev_mul ev_sum ev_C ev_X
  ev_pow ev_one ev_smul continuous_ev visible_X Space lift inner_lift evC read inner_read read_apply)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N}

theorem outside_eq : outside a a = Finset.univ.erase a := by
  ext k
  simp [mem_outside]

theorem sum_outside {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ k, f k = f a + ∑ k ∈ outside a a, f k := by
  rw [outside_eq, Finset.add_sum_erase _ _ (Finset.mem_univ a)]

theorem prod_outside {M : Type*} [CommMonoid M] (f : Fin N → M) :
    ∏ k, f k = f a * ∏ k ∈ outside a a, f k := by
  rw [outside_eq, Finset.mul_prod_erase _ _ (Finset.mem_univ a)]

omit [Fintype I] in
theorem ev_radius (i : I) (σ : I → Spin N) : ev (radius a a i) σ = (σ i).val a ^ 2 := by
  have h : ∑ k, (σ i).val k ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere (σ i)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have h2 := sum_outside (a := a) fun k => (σ i).val k ^ 2
  simp only [radius, ev_sub, ev_one, ev_sum, ev_pow, ev_X]
  change 1 - ∑ k ∈ outside a a, (σ i).val k ^ 2 = _
  linarith only [h, h2]

omit [Fintype I] in
theorem visible_radius (i : I) : radius a a i ∈ visible I a a :=
  sub_mem (one_mem _) (sum_mem fun _ hk => pow_mem
    (visible_X (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.1 i) 2)

omit [Fintype I] in
theorem totalDegree_radius (i : I) : (radius a a i : Poly I N).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun k _ => ?_))
  exact (totalDegree_X_pow _ _).le

/-- The visible average of a monomial. -/
def averageMonomial (a : Fin N) (s : I × Fin N →₀ ℕ) : Poly I N :=
  ∏ i, (C (if _root_.Even (s (i, a)) then 1 else 0) * radius a a i ^ (s (i, a) / 2) *
    ∏ k ∈ outside a a, X (i, k) ^ s (i, k))

theorem mean_unit (x : ℝ) (n : ℕ) : 2⁻¹ * ∑ t : ℤˣ, (unit t * x) ^ n =
    (if _root_.Even n then 1 else 0) * (x ^ 2) ^ (n / 2) := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have h1 : unit (-1) = -1 := by simp [unit]
  rw [hu, Finset.sum_pair (by decide), unit_one, h1, one_mul, neg_one_mul]
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow, ite_eq_left he, one_mul, ← pow_mul, Nat.two_mul_div_two_of_even he]
    ring
  · rw [ho.neg_pow, ite_eq_right (Nat.not_even_iff_odd.mpr ho), zero_mul, add_neg_cancel, mul_zero]

theorem averageMonomial_visible (s : I × Fin N →₀ ℕ) :
    averageMonomial a s ∈ visible I a a :=
  prod_mem fun i _ => mul_mem (mul_mem ((visible I a a).algebraMap_mem _)
    (pow_mem (visible_radius i) _)) (prod_mem fun _ hk => pow_mem
      (visible_X (mem_outside.mp hk).1 (mem_outside.mp hk).1 i) _)

theorem totalDegree_averageMonomial (s : I × Fin N →₀ ℕ) :
    (averageMonomial a s).totalDegree ≤ s.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [sum_outside (a := a) fun k => s (i, k)]
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun k _ =>
      (totalDegree_X_pow _ _).le)))
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (totalDegree_radius i)).trans ?_)
  exact Nat.div_mul_le_self _ _

variable [DecidableEq I]

theorem average_monomial (s : I × Fin N →₀ ℕ) (σ : I → Spin N) :
    average a (ev (monomial s 1)) σ = ev (averageMonomial a s) σ := by
  let c (i : I) := ∏ k ∈ outside a a, (σ i).val k ^ s (i, k)
  have hg (ε : I → ℤˣ) : ev (monomial s 1) (flip a ε σ) =
      ∏ i, (unit (ε i) * (σ i).val a) ^ s (i, a) * c i := by
    rw [Projection.ev_monomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_outside (a := a), flip_hidden]
    exact congrArg _ (Finset.prod_congr rfl fun k hk => by
      rw [flip_other ε σ i (mem_outside.mp hk).1])
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset ℤˣ)) fun i t =>
    (unit t * (σ i).val a) ^ s (i, a) * c i
  rw [Fintype.piFinset_univ] at h
  have h2 : (Fintype.card (I → ℤˣ) : ℝ)⁻¹ = ∏ _i : I, (2 : ℝ)⁻¹ := by
    have hu : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hu, Finset.prod_const, Finset.card_univ, inv_pow]
    push_cast
    rfl
  simp only [average, hg]
  rw [← h, h2, ← Finset.prod_mul_distrib, averageMonomial, ev, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc, mean_unit]
  simp only [map_mul, map_pow, map_prod, eval_C, eval_X]
  change _ = _ * ev (radius a a i) σ ^ _ * c i
  rw [ev_radius]

/-- The average of a polynomial. -/
theorem average_ev (a : Fin N) (p : Poly I N) : ∃ q ∈ visible I a a,
    q.totalDegree ≤ p.totalDegree ∧ ∀ σ, average a (ev p) σ = ev q σ := by
  refine ⟨∑ s ∈ p.support, p.coeff s • averageMonomial a s,
    sum_mem fun s _ => Subalgebra.smul_mem _ (averageMonomial_visible s) _,
    totalDegree_finsetSum_le fun s hs => (totalDegree_smul_le _ _).trans
      ((totalDegree_averageMonomial s).trans (le_totalDegree hs)), fun σ => ?_⟩
  have he (τ : I → Spin N) : ev p τ = ∑ s ∈ p.support, p.coeff s * ev (monomial s 1) τ := by
    conv_lhs => rw [← support_sum_monomial_coeff p, ev_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ev_smul, smul_monomial, smul_eq_mul, mul_one]
  simp only [average, he, ev_sum, ev_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← average_monomial, average, ← Finset.mul_sum]
  ring

def averageC (a : Fin N) (F : C(I → Spin N, ℝ)) : C(I → Spin N, ℝ) :=
  ⟨average a F, continuous_average F.continuous⟩

/-- The readings unchanged by averaging over the hidden signs. -/
def invariant (I : Type) [Fintype I] [DecidableEq I] (a : Fin N) : Submodule ℝ (Space I N) :=
  (Submodule.span ℝ (Set.range fun F : C(I → Spin N, ℝ) => lift F - lift (averageC a F)))ᗮ

instance : (invariant I a).HasOrthogonalProjection :=
  inferInstanceAs (Submodule.HasOrthogonalProjection (Submodule.span ℝ
    (Set.range fun F : C(I → Spin N, ℝ) => lift F - lift (averageC a F)))ᗮ)

theorem mem_invariant {y : Space I N} :
    y ∈ invariant I a ↔ ∀ F, ⟪y, lift F⟫_ℝ = ⟪y, lift (averageC a F)⟫_ℝ := by
  constructor
  · intro h F
    have := (Submodule.mem_orthogonal' _ _).mp h _ (Submodule.subset_span ⟨F, rfl⟩)
    rwa [inner_sub_right, sub_eq_zero] at this
  · intro h
    refine (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, rfl⟩ := hx
      rw [inner_sub_right, h F, sub_self]
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right, hx, hz, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

theorem lift_mem {G : C(I → Spin N, ℝ)} (hG : Blind a G) :
    lift G ∈ invariant I a := mem_invariant.mpr fun F => by
  rw [inner_lift, inner_lift]
  exact (integral_mul_average hG G.continuous F.continuous).symm

theorem read_invariant {p : Poly I N} (hp : p ∈ visible I a a) : read p ∈ invariant I a :=
  lift_mem (blind_ev hp)

/-- An invariant reading sees a polynomial through its average. -/
theorem exists_replacement (a : Fin N) (q : Poly I N) : ∃ p ∈ visible I a a,
    p.totalDegree ≤ q.totalDegree ∧ ∀ z ∈ invariant I a, ⟪z, read q⟫_ℝ = ⟪z, read p⟫_ℝ := by
  obtain ⟨p, hp, hd, h⟩ := average_ev a q
  refine ⟨p, hp, hd, fun z hz => ?_⟩
  have he : averageC a (evC q) = evC p := ContinuousMap.ext h
  rw [read_apply, mem_invariant.mp hz (evC q), he, read_apply]

/-- A continuous factor without the hidden signs can be moved to the other side. -/
theorem exists_mul {y : Space I N} (hy : y ∈ invariant I a)
    {c : C(I → Spin N, ℝ)} (hc : Blind a c) :
    ∃ z ∈ invariant I a, ∀ F, ⟪z, lift F⟫_ℝ = ⟪y, lift (c * F)⟫_ℝ := by
  have hm : MemLp (fun σ => c σ * y σ) 2 (prior I N) :=
    MemLp.of_le_mul (c := ‖c‖) (Lp.memLp y)
      (c.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y))
      (ae_of_all _ fun σ => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm σ) (norm_nonneg _)))
  let z : Space I N := MemLp.toLp _ hm
  have h (F : C(I → Spin N, ℝ)) : ⟪z, lift F⟫_ℝ = ⟪y, lift (c * F)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hm, F.coeFn_toLp (p := 2) (𝕜 := ℝ) (prior I N),
      (c * F).coeFn_toLp (p := 2) (𝕜 := ℝ) (prior I N)] with σ h1 h2 h3
    change ⟪z σ, ContinuousMap.toLp 2 (prior I N) ℝ F σ⟫_ℝ =
      ⟪y σ, ContinuousMap.toLp 2 (prior I N) ℝ (c * F) σ⟫_ℝ
    rw [h1, h2, h3, ContinuousMap.mul_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨z, mem_invariant.mpr fun F => ?_, h⟩
  rw [h, h, mem_invariant.mp hy (c * F)]
  congr 2
  exact ContinuousMap.ext fun σ => average_mul hc σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
