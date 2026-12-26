module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Drift
import Mathlib.Tactic

/-! Spectral cutoffs as in Large.Sign.Vanish for the positive-field
drift. Coercivity on visible gradients rules out nonconstant orthogonal vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open FixedCenter.Large.Sign (Steady invariant radialForm norm_rot_le_form exists_replacement read_invariant)
open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_mul ev_X continuous_ev read inner_read
  integrable_ev integrable_sq norm_read_sq evC rot_visible visible_pderiv lift inner_lift cutoff
  tendsto_cutoff exists_component cutoff_eq_one inner_rot fixed_all inner_of_fixed
  totalDegree_rot_le Space read_apply)
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {S : Poly I N}
  {s : ℝ}

omit [DecidableEq I] in
/-- The weighted gradient form with the full weight. -/
def form (a : Fin N) (S φ : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a a, ∫ σ, ev (X (i, a) * ((pderiv (i, k) φ *
    pderiv (i, k) φ))) σ * Real.exp (ev S σ) ∂prior I N

omit [DecidableEq I] in
theorem band_smooth (S : Poly I N) (D : ℕ) {φ : ℕ → Poly I N} (h : ∀ k, φ k ∈ visible I a a)
    (R : ℕ) (hR : ∑ k ∈ Finset.range (2 * R), cutoff R k • φ k ∈ visible I a a) :
    band a S D (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k)
      (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k) = ∑ k ∈ Finset.range (2 * R),
        ∑ l ∈ Finset.range (2 * R), cutoff R k * cutoff R l * band a S D (φ k) (φ l) := by
  classical
  have h1 (ψ : Poly I N) : band a S D (∑ k ∈ Finset.range (2 * R), cutoff R k • φ k) ψ =
      ∑ k ∈ Finset.range (2 * R), cutoff R k * band a S D (φ k) ψ := by
    rw [← inner_drop S D hR, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, inner_drop S D (h k)]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [band_comm, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [band_comm S D (φ l), mul_assoc]

theorem hasSum_form (S : Poly I N) {φ : Poly I N} (h : φ ∈ visible I a a) :
    HasSum (fun D => band a S D φ φ) (form a S φ) := by
  have hs := ((innerSL ℝ (read φ)).comp lift).hasSum (hasSum_drop (a := a) S φ)
  have he : ((innerSL ℝ (read φ)).comp lift) (evC (drift a S φ) * Projection.weight S) =
      form a S φ := by
    change ⟪read φ, lift _⟫_ℝ = _
    rw [read_apply, inner_lift, form, ← integral_drift S h φ]
    exact integral_congr_ae (ae_of_all _ fun σ => (mul_assoc _ _ _).symm)
  rw [he] at hs
  exact hs.congr_fun fun D => (inner_drop S D h φ).symm

/-- Cutoffs of a reading orthogonal to the drift. -/
theorem exists_smooth (hS : Steady a S s) {y : Space I N} (hy : y ∈ invariant I a)
    (h0 : ∀ ψ ∈ visible I a a, ⟪y, lift (evC (drift a S ψ) * Projection.weight S)⟫_ℝ = 0) :
    ∃ A : ℕ → Poly I N, (∀ R, A R ∈ visible I a a) ∧
      Tendsto (fun R => form a S (A R)) atTop (𝓝 0) ∧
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
  have ht := tendsto_cutoff (d := d) (c := bandCost I N s) (a := fun k => ‖read (φ k)‖)
    (B := fun D k l => band a S D (φ k) (φ l)) (bandCost_nonneg hs0) (fun k => norm_nonneg _)
    (fun D k l => band_comm S D _ _)
    (fun D k l => abs_band_le hS D (hv k) (hv l) (hd k) (hd l))
    (fun D k l hk => by
      rw [← inner_drop S D (hv k)]
      exact hz' _ k hk _ (totalDegree_drop le_rfl D (hd l)))
    (fun l => by
      have h := ((innerSL ℝ y).comp lift).hasSum (hasSum_drop (a := a) S (φ l))
      have he : ((innerSL ℝ y).comp lift) (evC (drift a S (φ l)) * Projection.weight S) = 0 :=
        h0 _ (hv l)
      rw [he] at h
      refine h.congr_fun fun D => ?_
      change _ = ⟪y, read (drop a S D (φ l))⟫_ℝ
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
def Coercive (a : Fin N) (S : Poly I N) : Prop :=
  ∃ r > 0, ∀ φ ∈ visible I a a, r * radialForm a φ ≤ form a S φ

theorem constant_of_orthogonal {b : Fin N} (hab : a ≠ b) (hs : Steady a S s)
    (hS : Coercive a S) {y : Space I N} (hy : y ∈ invariant I a)
    (h0 : ∀ ψ ∈ visible I a a, ⟪y, lift (evC (drift a S ψ) * Projection.weight S)⟫_ℝ = 0)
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

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
