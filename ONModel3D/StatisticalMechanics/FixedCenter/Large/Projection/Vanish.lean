module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Commutator
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Component
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Drift
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rigid

/-! A visible reading orthogonal to the weighted drift is constant,
center-kernel/projection.md, lines 160–200. The gradient form of its smooth
degree cutoffs tends to zero by the double commutator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N}

/-- The gradient form with the full weight. -/
def form (a b : Fin N) (S φ : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a b, ∫ σ, ev (X (i, a) * (pderiv (i, k) φ * pderiv (i, k) φ)) σ *
    Real.exp (ev S σ) ∂prior I N

/-- The gradient form with the squared hidden radius as weight. -/
def radialForm (a b : Fin N) (φ : Poly I N) : ℝ :=
  ∑ i, ∑ k ∈ outside a b, ∫ σ, ((σ i).val a ^ 2 + (σ i).val b ^ 2) *
    ev (pderiv (i, k) φ) σ ^ 2 ∂prior I N

omit [DecidableEq I] in
/-- An invariant reading sees a polynomial through its angular average. -/
theorem exists_replacement (hab : a ≠ b) (q : Poly I N) : ∃ p ∈ visible I a b,
    p.totalDegree ≤ q.totalDegree ∧ ∀ z ∈ invariant hab, ⟪z, read q⟫_ℝ = ⟪z, read p⟫_ℝ := by
  obtain ⟨p, hp, hd, h⟩ := average_ev hab q
  refine ⟨p, hp, hd, fun z hz => ?_⟩
  have he : averageC hab (evC q) = evC p := ContinuousMap.ext h
  rw [read_apply, mem_invariant.mp hz (evC q), he, read_apply]

omit [DecidableEq I] in
theorem read_invariant (hab : a ≠ b) {p : Poly I N} (hp : p ∈ visible I a b) :
    read p ∈ invariant hab := lift_mem hab (visible_ev hab hp)

/-- The smooth cutoff of the components. -/
def smooth (φ : ℕ → Poly I N) (R : ℕ) : Poly I N := ∑ k ∈ Finset.range (2 * R), cutoff R k • φ k

omit [Fintype I] [DecidableEq I] in
theorem smooth_visible {φ : ℕ → Poly I N} (h : ∀ k, φ k ∈ visible I a b) (R : ℕ) :
    smooth φ R ∈ visible I a b :=
  sum_mem fun k _ => Subalgebra.smul_mem _ (h k) _

theorem band_smooth (S : Poly I N) (D : ℕ) {φ : ℕ → Poly I N} (h : ∀ k, φ k ∈ visible I a b)
    (R : ℕ) : band a b S D (smooth φ R) (smooth φ R) = ∑ k ∈ Finset.range (2 * R),
      ∑ l ∈ Finset.range (2 * R), cutoff R k * cutoff R l * band a b S D (φ k) (φ l) := by
  have h1 (ψ : Poly I N) : band a b S D (smooth φ R) ψ =
      ∑ k ∈ Finset.range (2 * R), cutoff R k * band a b S D (φ k) ψ := by
    rw [← inner_drop S D (smooth_visible h R), smooth, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_left, inner_drop S D (h k)]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [band_comm, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [band_comm S D (φ l), mul_assoc]

theorem hasSum_form (S : Poly I N) {φ : Poly I N} (h : φ ∈ visible I a b) :
    HasSum (fun D => band a b S D φ φ) (form a b S φ) := by
  have hs := ((innerSL ℝ (read φ)).comp lift).hasSum (hasSum_drop (a := a) (b := b) S φ)
  have he : ((innerSL ℝ (read φ)).comp lift) (evC (drift a b S φ) * weight S) = form a b S φ := by
    change ⟪read φ, lift _⟫_ℝ = _
    rw [read_apply, inner_lift, form, ← integral_drift S h φ]
    exact integral_congr_ae (ae_of_all _ fun σ => (mul_assoc _ _ _).symm)
  rw [he] at hs
  exact hs.congr_fun fun D => (inner_drop S D h φ).symm

/-- Cutoffs of a reading orthogonal to the drift. -/
theorem exists_smooth (hab : a ≠ b) (S : Poly I N) {y : Space I N}
    (hy : y ∈ invariant hab)
    (h0 : ∀ ψ ∈ visible I a b, ⟪y, lift (evC (drift a b S ψ) * weight S)⟫_ℝ = 0) :
    ∃ A : ℕ → Poly I N, (∀ R, A R ∈ visible I a b) ∧
      Tendsto (fun R => form a b S (A R)) atTop (𝓝 0) ∧
      ∀ q : Poly I N, ∀ᶠ R in atTop, ∀ p : Poly I N, p.totalDegree ≤ q.totalDegree →
        ⟪read (A R), read p⟫_ℝ = ⟪y, read p⟫_ℝ := by
  obtain ⟨φ, hv, hd, hs, hc, hz⟩ := exists_component a b y
  have hc' (n : ℕ) (q : Poly I N) (hq : q.totalDegree ≤ n) :
      ∑ k ∈ Finset.range (n + 1), ⟪read (φ k), read q⟫_ℝ = ⟪y, read q⟫_ℝ := by
    obtain ⟨p, hp, hpd, he⟩ := exists_replacement hab q
    rw [he y hy, ← hc n p hp (hpd.trans hq)]
    exact Finset.sum_congr rfl fun k _ => he _ (read_invariant hab (hv k))
  have hz' (n k : ℕ) (hk : n < k) (q : Poly I N) (hq : q.totalDegree ≤ n) :
      ⟪read (φ k), read q⟫_ℝ = 0 := by
    obtain ⟨p, hp, hpd, he⟩ := exists_replacement hab q
    rw [he _ (read_invariant hab (hv k)), hz n k hk p hp (hpd.trans hq)]
  let d := S.totalDegree
  have ht := tendsto_cutoff (d := d) (c := bandCost a b S) (a := fun k => ‖read (φ k)‖)
    (B := fun D k l => band a b S D (φ k) (φ l)) (bandCost_nonneg a b S) (fun k => norm_nonneg _)
    (fun D k l => band_comm S D _ _)
    (fun D k l => abs_band_le hab S D (hv k) (hv l) (hd k) (hd l))
    (fun D k l hk => by
      rw [← inner_drop S D (hv k)]
      exact hz' _ k hk _ (totalDegree_drop le_rfl D (hd l)))
    (fun l => by
      have h := ((innerSL ℝ y).comp lift).hasSum (hasSum_drop (a := a) (b := b) S (φ l))
      have he : ((innerSL ℝ y).comp lift) (evC (drift a b S (φ l)) * weight S) = 0 :=
        h0 _ (hv l)
      rw [he] at h
      refine h.congr_fun fun D => ?_
      change _ = ⟪y, read (drop a b S D (φ l))⟫_ℝ
      rw [← hc' _ _ (totalDegree_drop le_rfl D (hd l))]
      exact Finset.sum_congr rfl fun k _ => (inner_drop S D (hv k) _).symm)
    hs (summable_bandCost a b S d)
  refine ⟨smooth φ, smooth_visible hv, ht.congr fun R => ?_, fun q => ?_⟩
  · simp only [← band_smooth S _ hv]
    exact (hasSum_form S (smooth_visible hv R)).tsum_eq
  · filter_upwards [eventually_ge_atTop (q.totalDegree + 1)] with R hR p hp
    rw [← hc' _ p hp, smooth, map_sum, sum_inner]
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

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
