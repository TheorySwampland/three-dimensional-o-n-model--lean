module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Commutator
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Component
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rigid

/-! A reading without hidden signs which is orthogonal to the weighted drift is
constant, center-kernel/projection.md, lines 160–200, with the single family
of generators of uniform-phase-diagram/center/sign.md, lines 116–121. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_mul ev_X continuous_ev read inner_read
  integrable_ev integrable_sq norm_read_sq evC rot_visible visible_pderiv lift inner_lift cutoff
  tendsto_cutoff exists_component cutoff_eq_one inner_rot fixed_all inner_of_fixed
  totalDegree_rot_le Space read_apply)
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {S : Poly I N} {c : I → ℝ}
  {s : ℝ}

omit [DecidableEq I] in
/-- The weighted gradient form with the full weight. -/
def form (a : Fin N) (c : I → ℝ) (S φ : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ *
    pderiv (i, k) φ))) σ * Real.exp (ev S σ) ∂prior I N

omit [DecidableEq I] in
/-- The gradient form with the squared hidden coordinate as weight. -/
def radialForm (a : Fin N) (φ : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a a, ∫ σ, (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N

omit [DecidableEq I] in
theorem band_smooth (S : Poly I N) (D : ℕ) {φ : ℕ → Poly I N} (h : ∀ k, φ k ∈ visible I a a)
    (R : ℕ) (hR : ∑ k ∈ Finset.range (2 * R), cutoff R k • φ k ∈ visible I a a) :
    band a c S D (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k)
      (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k) = ∑ k ∈ Finset.range (2 * R),
        ∑ l ∈ Finset.range (2 * R), cutoff R k * cutoff R l * band a c S D (φ k) (φ l) := by
  classical
  have h1 (ψ : Poly I N) : band a c S D (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k) ψ =
      ∑ k ∈ Finset.range (2 * R), cutoff R k * band a c S D (φ k) ψ := by
    rw [← inner_drop S D hR, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, inner_drop S D (h k)]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [band_comm, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [band_comm S D (φ l), mul_assoc]

theorem hasSum_form (S : Poly I N) {φ : Poly I N} (h : φ ∈ visible I a a) :
    HasSum (fun D => band a c S D φ φ) (form a c S φ) := by
  have hs := ((innerSL ℝ (read φ)).comp lift).hasSum (hasSum_drop (a := a) (c := c) S φ)
  have he : ((innerSL ℝ (read φ)).comp lift) (evC (drift a c S φ) * Projection.weight S) =
      form a c S φ := by
    change ⟪read φ, lift _⟫_ℝ = _
    rw [read_apply, inner_lift, form, ← integral_drift S h φ]
    exact integral_congr_ae (ae_of_all _ fun σ => (mul_assoc _ _ _).symm)
  rw [he] at hs
  exact hs.congr_fun fun D => (inner_drop S D h φ).symm

/-- Cutoffs of a reading orthogonal to the drift. -/
theorem exists_smooth (hS : Steady a S s) {y : Space I N} (hy : y ∈ invariant I a)
    (h0 : ∀ ψ ∈ visible I a a, ⟪y, lift (evC (drift a c S ψ) * Projection.weight S)⟫_ℝ = 0) :
    ∃ A : ℕ → Poly I N, (∀ R, A R ∈ visible I a a) ∧
      Tendsto (fun R => form a c S (A R)) atTop (𝓝 0) ∧
      ∀ q : Poly I N, ∀ᶠ R in atTop, ∀ p : Poly I N, p.totalDegree ≤ q.totalDegree →
        ⟪read (A R), read p⟫_ℝ = ⟪y, read p⟫_ℝ := by
  have hs0 : 0 ≤ s := zero_le_one.trans hS.one_le
  obtain ⟨φ, hv, hd, hs, hc, hz⟩ := exists_component a a y
  have hc' (n : ℕ) (q : Poly I N) (hq : q.totalDegree ≤ n) :
      ∑ k ∈ Finset.range (n + 1), ⟪read (φ k), read q⟫_ℝ = ⟪y, read q⟫_ℝ := by
    obtain ⟨p, hp, hpd, he⟩ := exists_replacement a q
    rw [he y hy, ← hc n p hp (hpd.trans hq)]
    exact Finset.sum_congr rfl fun k _ => he _ (read_invariant (hv k))
  have hz' (n k : ℕ) (hk : n < k) (q : Poly I N) (hq : q.totalDegree ≤ n) :
      ⟪read (φ k), read q⟫_ℝ = 0 := by
    obtain ⟨p, hp, hpd, he⟩ := exists_replacement a q
    rw [he _ (read_invariant (hv k)), hz n k hk p hp (hpd.trans hq)]
  let d := S.totalDegree
  have ht := tendsto_cutoff (d := d) (c := bandCost I N c s) (a := fun k => ‖read (φ k)‖)
    (B := fun D k l => band a c S D (φ k) (φ l)) (bandCost_nonneg hs0) (fun k => norm_nonneg _)
    (fun D k l => band_comm S D _ _)
    (fun D k l => abs_band_le hS D (hv k) (hv l) (hd k) (hd l))
    (fun D k l hk => by
      rw [← inner_drop S D (hv k)]
      exact hz' _ k hk _ (totalDegree_drop le_rfl D (hd l)))
    (fun l => by
      have h := ((innerSL ℝ y).comp lift).hasSum (hasSum_drop (a := a) (c := c) S (φ l))
      have he : ((innerSL ℝ y).comp lift) (evC (drift a c S (φ l)) * Projection.weight S) = 0 :=
        h0 _ (hv l)
      rw [he] at h
      refine h.congr_fun fun D => ?_
      change _ = ⟪y, read (drop a c S D (φ l))⟫_ℝ
      rw [← hc' _ _ (totalDegree_drop le_rfl D (hd l))]
      exact Finset.sum_congr rfl fun k _ => (inner_drop S D (hv k) _).symm)
    hs (summable_bandCost hs0 d)
  let sm (R : ℕ) : Poly I N := ∑ k ∈ Finset.range (2 * R), cutoff R k • φ k
  have hsm (R : ℕ) : sm R ∈ visible I a a := sum_mem fun k _ => Subalgebra.smul_mem _ (hv k) _
  refine ⟨sm, hsm, ht.congr fun R => ?_, fun q => ?_⟩
  · simp only [← band_smooth S _ hv R (hsm R)]
    exact (hasSum_form S (hsm R)).tsum_eq
  · filter_upwards [eventually_ge_atTop (q.totalDegree + 1)] with R hR p hp
    rw [← hc' _ p hp]
    change ⟪read (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k), read p⟫_ℝ = _
    rw [map_sum, sum_inner]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr
      (show q.totalDegree + 1 ≤ 2 * R by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_smul, real_inner_smul_left, cutoff_eq_one, one_mul]
      have := Finset.mem_range.mp hk
      omega
    · intro k _ hk
      rw [map_smul, real_inner_smul_left, hz' q.totalDegree k (by
        have := Finset.mem_range.not.mp hk
        omega) p hp, mul_zero]

/-- The gradient form dominates the form weighted by the squared hidden coordinate. -/
def Coercive (a : Fin N) (c : I → ℝ) (S : Poly I N) : Prop :=
  ∃ r > 0, ∀ φ ∈ visible I a a, r * radialForm a φ ≤ form a c S φ

theorem norm_rot_le_form {φ : Poly I N} (hφ : φ ∈ visible I a a) {k : Fin N}
    (hk : k ∈ outside a a) (i : I) :
    ‖read (rot a k (Pi.single i 1) φ)‖ ^ 2 ≤ radialForm a φ := by
  have hi (i : I) (k : Fin N) : Integrable (fun σ : I → Spin N =>
      (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2) (prior I N) := by
    refine (integrable_ev (X (i, a) ^ 2 * pderiv (i, k) φ ^ 2)).congr
      (Eventually.of_forall fun σ => ?_)
    simp
  have hn (i : I) (k : Fin N) : 0 ≤ ∫ σ : I → Spin N,
      (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N :=
    integral_nonneg fun σ => by positivity
  refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (fun k _ => hn i k) hk).trans
    (Finset.single_le_sum (f := fun i => ∑ k ∈ outside a a, ∫ σ : I → Spin N,
      (σ i).val a ^ 2 * ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N)
      (fun i _ => Finset.sum_nonneg fun k _ => hn i k) (Finset.mem_univ i)))
  rw [norm_read_sq]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [rot_visible (mem_outside.mp hk).1.symm i (hφ i).1, ev_mul, ev_X, mul_pow]

theorem constant_of_orthogonal {b : Fin N} (hab : a ≠ b) (hs : Steady a S s)
    (hS : Coercive a c S) {y : Space I N} (hy : y ∈ invariant I a)
    (h0 : ∀ ψ ∈ visible I a a, ⟪y, lift (evC (drift a c S ψ) * Projection.weight S)⟫_ℝ = 0)
    (p : Poly I N) :
    ⟪y, read p⟫_ℝ = ⟪y, read (1 : Poly I N)⟫_ℝ * ∫ σ, ev p σ ∂prior I N := by
  obtain ⟨A, hv, ht, he⟩ := exists_smooth hs hy h0
  obtain ⟨r, hr, hco⟩ := hS
  refine inner_of_fixed hab (fixed_all (a := a) fun k hk i q => ?_) p
  have hko : k ∈ outside a a := mem_outside.mpr ⟨hk, hk⟩
  have hn : Tendsto (fun R => ‖read (rot a k (Pi.single i 1) (A R))‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun R => ‖read (rot a k (Pi.single i 1) (A R))‖ ^ 2) atTop (𝓝 0) := by
      have hd := ht.div_const r
      rw [zero_div] at hd
      refine squeeze_zero (fun R => sq_nonneg _) (fun R => ?_) hd
      rw [le_div_iff₀ hr, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_rot_le_form (hv R) hko i) hr.le).trans (hco _ (hv R))
    have hs := hsq.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  have hl : Tendsto (fun R => ⟪read (A R), read (rot a k (Pi.single i 1) q)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => ?_) (by simpa using hn.mul_const ‖read q‖)
    rw [inner_rot hk.symm, norm_neg]
    exact norm_inner_le_norm _ _
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [he q] with R hR
  exact (hR _ (totalDegree_rot_le hk.symm _ q)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
