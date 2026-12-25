module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Mirror
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Inequalities for the conditional mean with given outer projections at a set of sites:
positivity in the plane, covariances of the coordinates which see the field, and the
defect inequality at one site, research/critical-state/work/moderate.md, section 1,
items 1 and 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram Filter
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {hab : a ≠ b} {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

theorem linearField_plane {b : Fin N} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (i : I) (p q : ℝ)
    (σ : I → Spin N) : linearField b (fun k j => (Pi.single i (1:ℝ) : I → ℝ) k *
      if j = a then p else if j = c then q else 0) σ = p * (σ i).val a + q * (σ i).val c := by
  rw [linearField, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hca,
        Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩⟩), Finset.sum_eq_zero fun j hj => ?_]
    · simp [hca]
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hj
      simp [h1, (Finset.mem_erase.mp h2).1]
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by simp [hk]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The variance of one spin in any direction of the plane of `a` and `c`. -/
theorem Easy.variance_plane_le (h : Easy hab J g U) (u v : E → I) (hca : c ≠ a) (hcb : c ≠ b)
    (i : I) (p q : ℝ) :
    mean (Large.Plane.energy a u v J g U) (fun σ => (p * (σ i).val a + q * (σ i).val c) ^ 2) -
        (mean (Large.Plane.energy a u v J g U) fun σ => p * (σ i).val a + q * (σ i).val c) ^ 2 ≤
      (p ^ 2 + q ^ 2) * mean (Large.Plane.energy a u v J g U) fun σ => (σ i).val b ^ 2 := by
  let r := Real.sqrt (p ^ 2 + q ^ 2)
  have hr : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg p) (sq_nonneg q))
  let f : I → ℝ := Pi.single i r
  let w (k : I) (j : Fin N) : ℝ := (Pi.single i (1:ℝ) : I → ℝ) k *
    if j = a then p else if j = c then q else 0
  have hf (k : I) : 0 ≤ f k := by
    simp only [f, Pi.single_apply]
    exact ite_nonneg (Real.sqrt_nonneg _) le_rfl
  have hw (k : I) : ∑ j ∈ Finset.univ.erase b, w k j ^ 2 ≤ f k ^ 2 := by
    by_cases hk : k = i
    · subst hk
      simp only [w, f, Pi.single_eq_same, one_mul, hr]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hca,
          Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩⟩), Finset.sum_eq_zero fun j hj => ?_]
      · simp [hca]
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hj
        simp [h1, (Finset.mem_erase.mp h2).1]
    · simp [w, f, hk]
  have h1 := (le_abs_self _).trans (covariance_linear_le (h.admits u v) hf hf hw hw)
  rw [covariance_reflected (h.continuous_energy u v) (h.mirror u v)] at h1
  have h2 (σ : I → Spin N) : projection f b σ * projection f b σ =
      (p ^ 2 + q ^ 2) * (σ i).val b ^ 2 := by
    have : projection f b σ = r * (σ i).val b := by simp [projection, f, Pi.single_apply]
    rw [this, ← hr]
    ring
  simp only [h2, LayerBridge.Capacity.mean_const_mul, covariance, w,
    funext (linearField_plane hab hca hcb i p q), linearField_plane hab hca hcb i p q, ← sq] at h1
  exact h1

section Conditional

variable (h : Easy hab J g U) (u v : E → I) (S : Finset I) (σ : I → Spin N)
include h

theorem look_first_nonneg (i : I) :
    0 ≤ look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  exact ge_of_tendsto' (ht _ (continuous_coord i a)) fun n => first_nonneg (hV n) u v i

theorem look_empty_nonneg (i j : I) :
    0 ≤ look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val b * (η j).val b) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  exact ge_of_tendsto' (ht _ ((continuous_coord i b).mul (continuous_coord j b)))
    fun n => empty_nonneg (hV n) u v i j

theorem look_split_nonneg (i j : I) : 0 ≤ look hab (Large.Plane.energy a u v J g U)
    (fun η => (η i).val a * (η j).val a - (η i).val b * (η j).val b) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  exact ge_of_tendsto' (ht _ (((continuous_coord i a).mul (continuous_coord j a)).sub
    ((continuous_coord i b).mul (continuous_coord j b)))) fun n => split_mean_nonneg (hV n) u v i j

theorem look_pow_four_le (i : I) :
    look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a) S σ ^ 4 ≤
      look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a ^ 2 - (η i).val b ^ 2) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  exact le_of_tendsto_of_tendsto' ((ht _ (continuous_coord i a)).pow 4)
    (ht _ (((continuous_coord i a).pow 2).sub ((continuous_coord i b).pow 2)))
      fun n => first_pow_four_le (hV n) u v i

/-- The conditional mean along the empty axis vanishes. -/
theorem look_empty_zero (i : I) :
    look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val b) S σ = 0 := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  refine tendsto_nhds_unique (ht _ (continuous_coord i b)) ?_
  simp only [mean_reflected ((hV _).mirror u v), tendsto_const_nhds]

/-- The Ward identity for the conditional mean. -/
theorem look_ward (i : I) : ∑ j, g j * look hab (Large.Plane.energy a u v J g U)
    (fun η => (η i).val b * (η j).val b) S σ =
      look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val a) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ =>
    (ht (fun η => (η i).val b * (η j).val b) ((continuous_coord i b).mul
      (continuous_coord j b))).const_mul (g j)) ?_
  simp only [ward (hV _) u v i]
  exact ht _ (continuous_coord i a)

/-- Item 1 for the conditional mean: covariances in directions which see the field. -/
theorem look_covariance_direction_le {f f' : I → ℝ} {d e : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i)
    (hd : ∑ j ∈ Finset.univ.erase b, d j ^ 2 ≤ 1) (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) :
    |look hab (Large.Plane.energy a u v J g U)
        (fun η => (∑ j ∈ Finset.univ.erase b, d j * projection f j η) *
          ∑ j ∈ Finset.univ.erase b, e j * projection f' j η) S σ -
      look hab (Large.Plane.energy a u v J g U)
        (fun η => ∑ j ∈ Finset.univ.erase b, d j * projection f j η) S σ *
      look hab (Large.Plane.energy a u v J g U)
        (fun η => ∑ j ∈ Finset.univ.erase b, e j * projection f' j η) S σ| ≤
      look hab (Large.Plane.energy a u v J g U)
        (fun η => projection f b η * projection f' b η) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  have hc (f : I → ℝ) (d : Fin N → ℝ) : Continuous fun η : I → Spin N =>
      ∑ j ∈ Finset.univ.erase b, d j * projection f j η :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_projection f j)
  exact le_of_tendsto_of_tendsto' ((ht _ ((hc f d).mul (hc f' e))).sub
    ((ht _ (hc f d)).mul (ht _ (hc f' e)))).abs
      (ht _ ((continuous_projection f b).mul (continuous_projection f' b)))
        fun n => (hV n).covariance_direction_le u v hf hf' hd he

/-- Item 1 for the conditional mean and one coordinate. -/
theorem look_covariance_le {f f' : I → ℝ} (hcb : c ≠ b) (hf : ∀ i, 0 ≤ f i)
    (hf' : ∀ i, 0 ≤ f' i) :
    |look hab (Large.Plane.energy a u v J g U)
        (fun η => projection f c η * projection f' c η) S σ -
      look hab (Large.Plane.energy a u v J g U) (projection f c) S σ *
        look hab (Large.Plane.energy a u v J g U) (projection f' c) S σ| ≤
      look hab (Large.Plane.energy a u v J g U)
        (fun η => projection f b η * projection f' b η) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  have hc (f : I → ℝ) (k : Fin N) := continuous_projection f k
  exact le_of_tendsto_of_tendsto' ((ht _ ((hc f c).mul (hc f' c))).sub
    ((ht _ (hc f c)).mul (ht _ (hc f' c)))).abs (ht _ ((hc f b).mul (hc f' b)))
      fun n => (hV n).covariance_coord_le u v hcb hf hf'

theorem look_variance_plane_le (hca : c ≠ a) (hcb : c ≠ b) (i : I) (p q : ℝ) :
    look hab (Large.Plane.energy a u v J g U) (fun η => (p * (η i).val a + q * (η i).val c) ^ 2) S σ -
        look hab (Large.Plane.energy a u v J g U)
          (fun η => p * (η i).val a + q * (η i).val c) S σ ^ 2 ≤
      (p ^ 2 + q ^ 2) *
        look hab (Large.Plane.energy a u v J g U) (fun η => (η i).val b ^ 2) S σ := by
  obtain ⟨V, hV, ht⟩ := h.exists_limit u v S σ
  have hc : Continuous fun η : I → Spin N => p * (η i).val a + q * (η i).val c :=
    (continuous_const.mul (continuous_coord i a)).add (continuous_const.mul (continuous_coord i c))
  exact le_of_tendsto_of_tendsto' ((ht _ (hc.pow 2)).sub ((ht _ hc).pow 2))
    ((ht _ ((continuous_coord i b).pow 2)).const_mul _)
      fun n => (hV n).variance_plane_le u v hca hcb i p q

end Conditional

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
