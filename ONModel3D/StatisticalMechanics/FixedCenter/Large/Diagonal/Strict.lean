module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Visit
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Limit

/-! The quadratic form of a circle system is bounded below at an independent set
by the squares of the coefficients times the second moments at reduced radii,
uniform-phase-diagram/arm/diagonal.md, (1) and lines 193–196. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Filter
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- The limit of the sums with a visit at `i` is a second moment at reduced radii. -/
theorem tendsto_visit (hB : Coupling B) {i : V} (hi : i ≠ g) (hlow : low B g i ∈ box V) :
    Tendsto (fun N => partialSum B g (visit B g i) N g 0 (low B g i)) atTop
      (𝓝 (value B 0 (low B g i) * value B (hop i g + hop i g) (low B g i))) := by
  have h1 := (solution_same (g := g) hB (hop i g)).tendsto hB (F := target B g i)
    (fun _ _ => rfl) 0 hlow
  have h2 := (solution_mixed hB hi hi).tendsto hB (F := sqr i * target B g i) (fun r R => by
    change R i ^ 2 * value B (r + hop i g) _ ^ 2 = _
    ring) 0 hlow
  have h3 := h1.sub (h2.const_mul 16)
  have hli : low B g i i = 1 / 4 := by
    rw [low, Finset.piecewise_eq_of_notMem _ _ _ (self_not_near hB i), Function.update_self]
  have h4 : flow B g (hop i g) (hop i g) g 0 (low B g i) -
      16 * mixed B g i i g 0 (low B g i) =
        value B 0 (low B g i) * value B (hop i g + hop i g) (low B g i) := by
    simp only [mixed, flow, cross, ite_true, hop_self, add_zero, zero_add, hli]
    ring
  rw [h4] at h3
  refine h3.congr fun N => ?_
  have h5 : partialSum B g (visit B g i) N g = partialSum B g (target B g i) N g -
      (16 : ℝ) • partialSum B g (sqr i * target B g i) N g := by
    simp only [partialSum, visit, map_sub, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [h5]
  rfl

/-- The constant of the lower bound at reduced radii. -/
def gain (d : ℕ) (κ K : ℝ) : ℝ := (cap d K)⁻¹ / 3600 * (κ ^ (2 * d) * share d)

theorem gain_pos {d : ℕ} {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) : 0 < gain d κ K :=
  mul_pos (div_pos (inv_pos.mpr (cap_pos hK)) (by norm_num)) (mul_pos (pow_pos hκ _) (share_pos d))

/-- The lower bound at an independent set. -/
theorem square_ge (hB : Coupling B) {A : Finset V} {d : ℕ} {κ K : ℝ} (hA : Sparse B g A d K)
    (hg : g ∉ A) (hK : 0 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hκ : ∀ i ∈ A, ∀ y ∈ near B g i, κ ≤ B i y) (w : V → ℝ) :
    gain d κ K * ∑ i ∈ A, w i ^ 2 * (value B 0 (low B g i) *
      value B (hop i g + hop i g) (low B g i)) ≤ square B g w g 0 1 := by
  have h1b : (1 : V → ℝ) ∈ box V := fun _ => ⟨zero_le_one, le_rfl⟩
  have hne (i : V) (hi : i ∈ A) : i ≠ g := fun h => hg (h ▸ hi)
  have hlow (i : V) : low B g i ∈ box V := fun x => by
    rw [low]
    by_cases hx : x ∈ near B g i
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
      exact ⟨by norm_num, by norm_num⟩
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact update_box h1b i ⟨by norm_num, by norm_num⟩ x
  let β := charges B g w
  let c := (cap d K)⁻¹ / 3600
  have hc : 0 < c := div_pos (inv_pos.mpr (cap_pos hK)) (by norm_num)
  have hβ : IsPos (β * β) := fun r R _ => mul_self_nonneg _
  -- one length of walks
  have h1 (N : ℕ) : gain d κ K * ∑ i ∈ A, w i ^ 2 * partialSum B g (visit B g i) N g 0 (low B g i) ≤
      partialSum B g (β * β) (N + 2 * d) g 0 1 := by
    let M := N + 2 * d
    let q (i : V) (t : V × V →₀ ℕ) : Prop := 1 ≤ leave t i ∧ ∀ p ∈ ring B g i, 1 ≤ t p
    let G (i : V) (t : V × V →₀ ℕ) : ℝ := act (remain B g t {i}) (goal B g i) 0 1
    have h2 (t : V × V →₀ ℕ) : c * ∑ i ∈ A.filter fun i => q i t, w i ^ 2 * G i t ≤
        act (powers (leave t) t) (β * β) 0 1 :=
      word_ge hB hK (hA.subset (Finset.filter_subset _ _))
        (fun h => hg (Finset.mem_of_mem_filter _ h)) w
        (fun i hi => (Finset.mem_filter.mp hi).2.1) (fun i hi => (Finset.mem_filter.mp hi).2.2) 0 h1b
    have h3 : c * ∑ i ∈ A, w i ^ 2 * ∑ t ∈ (shapes B g M).filter (q i), weight B g M t * G i t ≤
        partialSum B g (β * β) M g 0 1 := by
      rw [partialSum_eq]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (h2 t) (weight_nonneg hB M t))
      simp only [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · ring
      · ring
    refine le_trans ?_ h3
    rw [gain, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hc.le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sum_visit_le hB (hne i hi) (hA.degree i hi) hκ0.le hκ1
      (hκ i hi) N 0) (sq_nonneg _)
  have h2 := (solution_square (g := g) hB w).tendsto hB (F := β * β)
    (fun r R => (sq (single B g w r R)).symm) 0 h1b
  have h3 : Tendsto (fun N => gain d κ K * ∑ i ∈ A, w i ^ 2 *
      partialSum B g (visit B g i) N g 0 (low B g i)) atTop
        (𝓝 (gain d κ K * ∑ i ∈ A, w i ^ 2 * (value B 0 (low B g i) *
          value B (hop i g + hop i g) (low B g i)))) :=
    (tendsto_finsetSum _ fun i hi =>
      (tendsto_visit hB (hne i hi) (hlow i)).const_mul _).const_mul _
  exact le_of_tendsto_of_tendsto' h3 (h2.comp (tendsto_add_atTop_nat (2 * d))) h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
