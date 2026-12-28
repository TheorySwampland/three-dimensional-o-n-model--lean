module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Flux
public import UniqueCFT.Analysis.HarmonicProfile

/-! Geometry of a single deleted ball. On compact sets of distinct magnetic points the
transition shells are disjoint at every sufficiently small dyadic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

variable {n k : ℕ} {x p : Point 2} {y : Config 2 n}

/-- The physical scale of a smooth deletion. -/
def width (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem width_tendsto : Tendsto width atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop

theorem width_antitone : Antitone width := by
  intro a b hab
  unfold width
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) hab)

/-- A single smooth deletion centered at `p`. -/
def gate (k : ℕ) (p x : Point 2) : ℝ := radialCut k (x - p)

theorem gate_smooth (k : ℕ) (p : Point 2) : ContDiff ℝ ∞ (gate k p) :=
  (radialCut_smooth k).comp (contDiff_id.sub contDiff_const)

theorem gate_zero (hx : radius (x - p) ≤ width k) : gate k p x = 0 := by
  have ht : (2:ℝ)^k * radius (x-p) ≤ 1 := by
    unfold width at hx
    rwa [mul_comm, ← le_div_iff₀ (by positivity), one_div]
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, ← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ht

theorem gate_one (hx : 2 * width k ≤ dist x p) : gate k p x = 1 := by
  have h : dist x p ≤ radius (x-p) := by
    rw [dist_eq_norm]
    exact UniqueCFT.norm_le_euclidean_radius _
  have hr : 2 ≤ (2:ℝ)^k * radius (x-p) := by
    rw [← div_le_iff₀' (by positivity), div_eq_mul_inv]
    exact hx.trans h
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, ← mul_pow]
  exact (by norm_num : (1:ℝ) + 1 ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hr _)

theorem gate_near (k : ℕ) (p : Point 2) : gate k p =ᶠ[𝓝 p] 0 := by
  have ht : Continuous (fun x => radius (x - p)) :=
    Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  have hp : radius (p - p) < width k := by simpa [radius] using width_pos k
  filter_upwards [ht.continuousAt.eventually_lt_const hp] with x hx
  exact gate_zero hx.le

theorem gate_derivative_far (hx : 2 * width k < dist x p) :
    fderiv ℝ (gate k p) x = 0 := by
  have he : gate k p =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [((continuous_id.dist continuous_const).tendsto x).eventually_const_lt hx]
      with z hz
    exact gate_one hz.le
  rw [he.fderiv_eq]
  simp

/-- A shell cannot hit the central point or the exterior of this compact ball. -/
theorem gate_derivative_support (k : ℕ) (p : Point 2) :
    tsupport (fderiv ℝ (gate k p)) ⊆ Metric.closedBall p (2 * width k) \ {p} := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hs : tsupport (fderiv ℝ (gate k p)) ⊆ Metric.closedBall p (2 * width k) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      exact Metric.mem_closedBall.mpr (le_of_not_gt fun h => hz (gate_derivative_far h))
    exact hs hx
  · rintro rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr (gate_near k x))
      (tsupport_fderiv_subset ℝ hx)

/-- At this scale all the closed transition shells are pairwise disjoint. -/
def Apart (k : ℕ) (y : Config 2 n) : Prop :=
  ∀ i j : Fin n, i ≠ j → 4 * width k < dist (y i) (y j)

theorem Apart.mono {k' : ℕ} (h : Apart k y) (hkk' : k ≤ k') : Apart k' y :=
  fun i j hij => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (width_antitone hkk') (by norm_num)) (h i j hij)

theorem Apart.injective (h : Apart k y) : Function.Injective y := by
  intro i j he
  by_contra hij
  have hp := h i j hij
  rw [he, dist_self] at hp
  exact (mul_pos (by norm_num) (width_pos k)).le.not_gt hp

theorem apart_eventually {L : Set (Config 2 n)} (hL : IsCompact L)
    (hd : ∀ y ∈ L, Function.Injective y) : ∀ᶠ k in atTop, ∀ y ∈ L, Apart k y := by
  have ht : Tendsto (fun k => 4 * width k) atTop (𝓝 0) := by
    simpa only [mul_zero] using width_tendsto.const_mul 4
  have hp (i j : Fin n) : ∀ᶠ k in atTop, ∀ y ∈ L, i ≠ j → 4 * width k < dist (y i) (y j) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ h => (h hij).elim
    obtain ⟨c, hc, he⟩ := hL.exists_forall_le'
      ((continuous_apply i).dist (continuous_apply j)).continuousOn
      (fun y hy => dist_pos.mpr ((hd y hy).ne hij))
    filter_upwards [ht.eventually_lt_const hc] with k hk y hy _
    exact hk.trans_le (he y hy)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hp i)] with k hk y hy i j
  exact hk i j y hy

theorem Apart.mask_one (h : Apart k y) : pairMask n k y = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : Apart k (Fin.tail y) := fun i j hij => h _ _ (Fin.succ_injective n |>.ne hij)
    rw [pairMask, ih ht, mul_one]
    refine Finset.prod_eq_one fun i _ => ?_
    exact gate_one (show 2 * width k ≤ dist (y 0) (y i.succ) from
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (width_pos k).le).trans
        (h _ _ (Fin.succ_ne_zero i).symm).le)

theorem Apart.other (h : Apart k y) {i j : Fin n} (hij : i ≠ j)
    (hx : x ∈ Metric.closedBall (y i) (2 * width k)) :
    2 * width k < dist x (y j) := by
  have h₁ := Metric.mem_closedBall.mp hx
  rw [dist_comm] at h₁
  linarith only [h i j hij, h₁, dist_triangle (y i) x (y j)]

theorem Apart.distinct (h : Apart k y) (i : Fin n)
    (hx : x ∈ tsupport (fderiv ℝ (gate k (y i)))) :
    Function.Injective (Fin.cons x y) := by
  obtain ⟨hball, hne⟩ := gate_derivative_support k (y i) hx
  refine Fin.cons_injective_iff.mpr ⟨?_, h.injective⟩
  rintro ⟨j,hj⟩
  by_cases hij : i = j
  · subst j
    exact hne hj.symm
  have ht := h.other hij hball
  rw [hj, dist_self] at ht
  exact (mul_pos (by norm_num) (width_pos k)).le.not_gt ht

theorem Apart.mask_derivative (h : Apart k y) (x : Point 2) :
    fderiv ℝ (fun z => collisionMask n k (Fin.cons z y)) x =
      ∑ i, fderiv ℝ (gate k (y i)) x := by
  simp only [collisionMask_cons, h.mask_one, mul_one]
  change fderiv ℝ (fun z => ∏ i, gate k (y i) z) x = _
  rw [fderiv_finsetProd (g := fun i => gate k (y i))
    (fun i _ => (gate_smooth _ _).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : 2 * width k < dist x (y i)
  · rw [gate_derivative_far hx, smul_zero]
  have he : (∏ j ∈ Finset.univ.erase i, gate k (y j) x) = 1 :=
    Finset.prod_eq_one fun j hj => gate_one
      (h.other (Finset.mem_erase.mp hj).1.symm (Metric.mem_closedBall.mpr (le_of_not_gt hx))).le
  rw [he, one_smul]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
