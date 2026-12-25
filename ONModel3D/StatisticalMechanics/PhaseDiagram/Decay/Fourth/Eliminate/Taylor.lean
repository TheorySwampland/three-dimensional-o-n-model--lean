module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Change

/-! The expansion of an even function along rays through the origin, and the Laplacian of
the product of a cutoff with a slow even function. No odd power appears below the fourth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Set
open scoped ContDiff Laplacian
open Propagate (slope)

variable {u v χ : Space → ℝ}

theorem fderiv_sum (L : Space →L[ℝ] ℝ) (x : Space) : L x = ∑ i, x i * L (Propagate.axis i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  simp [Propagate.axis]

theorem ray_deriv (hv : Smooth v) (x : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v (s • x)) (∑ i, x i * slope v i (t • x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by simpa using (hasDerivAt_id t).smul_const x
  have h2 := (hv.smooth.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (fderiv_sum _ x)

/-- Integration of an expansion of the slopes along the rays. -/
theorem ray_step (hv : Smooth v) {a : Fin 3 → Space → ℝ} {C : Fin 3 → ℝ} {k m : ℕ}
    (pC : ∀ i, 0 ≤ C i) (h : ∀ i x t, ‖x‖ ≤ 1 → 0 ≤ t → t ≤ 1 →
      |slope v i (t • x) - a i x * t^k| ≤ C i * t^m) {x : Space} {t : ℝ} (hx : ‖x‖ ≤ 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |v (t • x) - v 0 - (∑ i, x i * a i x) / (k+1) * t^(k+1)| ≤ (∑ i, C i) * t^(m+1) := by
  set A := ∑ i, x i * a i x with hA
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => v (s • x) - A / (k+1) * s^(k+1))
      (∑ i, x i * (slope v i (s • x) - a i x * s^k)) s := by
    refine ((ray_deriv hv x s).sub ((hasDerivAt_pow (k+1) s).const_mul (A/(k+1)))).congr_deriv ?_
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    have : A/(k+1) * (((k+1 : ℕ) : ℝ) * s^(k+1-1)) = A * s^k := by
      push_cast
      field_simp
    rw [this,hA,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖∑ i, x i * (slope v i (s • x) - a i x * s^k)‖ ≤ (∑ i, C i) * t^m := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,Real.norm_eq_abs (slope v i (s • x) - _)]
    have h2 : ‖x i‖ ≤ 1 := (PiLp.norm_apply_le x i).trans hx
    have h3 := h i x s hx hs.1 (hs.2.le.trans h1)
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2.le m) (pC i)
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (h3.trans h4)
  have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hd s).hasDerivWithinAt) hb t
    ⟨h0,le_rfl⟩
  rw [sub_zero,Real.norm_eq_abs,zero_smul,zero_pow (Nat.succ_ne_zero k),mul_zero,sub_zero] at this
  rw [pow_succ t m,← mul_assoc]
  convert this using 2
  ring

theorem slope_neg {ε : ℝ} (hv : Smooth v) (h : ∀ x, v (-x) = ε * v x) (i : Fin 3) (x : Space) :
    slope v i (-x) = -(ε * slope v i x) := by
  have h1 := congrFun (Propagate.slope_affine hv.smooth (-1) 0 i) x
  have h2 : (fun y : Space => v ((-1:ℝ) • y - 0)) = fun y => ε * v y := funext fun y => by
    rw [neg_one_smul,sub_zero,h]
  rw [h2,neg_one_smul,sub_zero] at h1
  have h3 : slope (fun y => ε * v y) i x = ε * slope v i x := by
    unfold Propagate.slope
    rw [fderiv_const_mul (hv.smooth.differentiable (by simp) x)]
    simp
  linarith

theorem slope_odd (hv : Smooth v) (h : ∀ x, v (-x) = v x) (i : Fin 3) (x : Space) :
    slope v i (-x) = -slope v i x := by
  simpa using slope_neg (ε := 1) hv (by simpa using h) i x

theorem slope_even (hv : Smooth v) (h : ∀ x, v (-x) = -v x) (i : Fin 3) (x : Space) :
    slope v i (-x) = slope v i x := by
  simpa using slope_neg (ε := -1) hv (by simpa using h) i x

theorem ray_one (hv : Smooth v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space) (t : ℝ), ‖x‖ ≤ 1 → 0 ≤ t →
    t ≤ 1 → |v (t • x) - v 0| ≤ C * t := by
  choose C pC hC using fun i => (hv.slope i).exists_bound
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => pC i,fun x t hx h0 h1 => ?_⟩
  simpa using ray_step (a := fun _ _ => 0) (k := 0) (m := 0) hv pC
    (fun i x t _ _ _ => by simpa using hC i (t • x)) hx h0 h1

theorem ray_two (hv : Smooth v) (he : ∀ x, v (-x) = v x) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : Space) (t : ℝ), ‖x‖ ≤ 1 → 0 ≤ t → t ≤ 1 → |v (t • x) - v 0| ≤ C * t^2 := by
  choose C pC hC using fun i => ray_one (hv.slope i)
  have hz (i : Fin 3) : slope v i 0 = 0 := by
    have := slope_odd hv he i 0
    rw [neg_zero] at this
    linarith
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => pC i,fun x t hx h0 h1 => ?_⟩
  simpa using ray_step (a := fun _ _ => 0) (k := 0) (m := 1) hv pC
    (fun i x t hx h0 h1 => by simpa [hz] using hC i x t hx h0 h1) hx h0 h1

theorem ray_three (hv : Smooth v) (ho : ∀ x, v (-x) = -v x) : ∃ (a : Space → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ (x : Space) (t : ℝ), ‖x‖ ≤ 1 → 0 ≤ t → t ≤ 1 → |v (t • x) - a x * t| ≤ C * t^3 := by
  choose C pC hC using fun i => ray_two (hv.slope i) (slope_even hv ho i)
  have hz : v 0 = 0 := by
    have := ho 0
    rw [neg_zero] at this
    linarith
  refine ⟨fun x => ∑ i, x i * slope v i 0,∑ i, C i,Finset.sum_nonneg fun i _ => pC i,
    fun x t hx h0 h1 => ?_⟩
  simpa [hz] using ray_step (a := fun i _ => slope v i 0) (k := 0) (m := 2) hv pC
    (fun i x t hx h0 h1 => by simpa using hC i x t hx h0 h1) hx h0 h1

theorem ray_four (hv : Smooth v) (he : ∀ x, v (-x) = v x) : ∃ (a : Space → ℝ) (C : ℝ), 0 ≤ C ∧
    ∀ (x : Space) (t : ℝ), ‖x‖ ≤ 1 → 0 ≤ t → t ≤ 1 → |v (t • x) - v 0 - a x * t^2| ≤ C * t^4 := by
  choose a C pC hC using fun i => ray_three (hv.slope i) (slope_odd hv he i)
  refine ⟨fun x => (∑ i, x i * a i x) / ((1:ℕ)+1),∑ i, C i,Finset.sum_nonneg fun i _ => pC i,
    fun x t hx h0 h1 => ?_⟩
  exact ray_step (a := a) (k := 1) (m := 3) hv pC
    (fun i x t hx h0 h1 => by simpa using hC i x t hx h0 h1) hx h0 h1

theorem laplacian_even (hv : Smooth v) (he : ∀ x, v (-x) = v x) (x : Space) :
    (Δ v) (-x) = (Δ v) x := by
  have h1 := Propagate.laplace_affine hv.smooth (-1) 0 x
  have h2 : (fun y : Space => v ((-1:ℝ) • y - 0)) = v := funext fun y => by
    rw [neg_one_smul,sub_zero,he]
  rw [h2,neg_one_smul,sub_zero] at h1
  linarith

/-- The Laplacian of a cutoff times a slow even function has no cubic term. -/
theorem cut_expansion (hχ : Smooth χ) (hs : ∀ x, χ x ≠ 0 → ‖x‖ ≤ 1) (hu : Smooth u)
    (he : ∀ x, u (-x) = u x) : ∃ (G : Space → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∀ x, |(Δ fun y => χ y * u (t • y - 0)) x - (u 0 * (Δ χ) x + t^2 * G x)| ≤
        C * t^4 * disk 1 x := by
  obtain ⟨a,A,pA,hA⟩ := ray_four hu he
  choose b B pB hB using fun i => ray_three (hu.slope i) (slope_odd hu he i)
  obtain ⟨D,pD,hD⟩ := ray_two hu.laplacian (laplacian_even hu he)
  obtain ⟨X,pX,hX⟩ := hχ.exists_bound
  obtain ⟨Y,pY,hY⟩ := hχ.laplacian.exists_bound
  choose Z pZ hZ using fun i => (hχ.slope i).exists_bound
  have pS : 0 ≤ ∑ i, Z i * B i := Finset.sum_nonneg fun i _ => mul_nonneg (pZ i) (pB i)
  refine ⟨fun x => χ x * (Δ u) 0 + 2 * ∑ i, slope χ i x * b i x + a x * (Δ χ) x,
    X * D + 2 * ∑ i, Z i * B i + Y * A,by positivity,fun t h0 h1 x => ?_⟩
  have hc : ContDiff ℝ ∞ fun y : Space => u (t • y - 0) :=
    hu.smooth.comp ((contDiff_const_smul t).sub contDiff_const)
  rw [Propagate.laplace_mul hχ.smooth hc,Propagate.laplace_affine hu.smooth]
  simp only [Propagate.slope_affine hu.smooth]
  simp only [sub_zero]
  have hi : χ x * (t^2 * (Δ u) (t • x)) + 2 * ∑ i, slope χ i x * (t * slope u i (t • x)) +
      u (t • x) * (Δ χ) x - (u 0 * (Δ χ) x + t^2 * (χ x * (Δ u) 0 +
        2 * ∑ i, slope χ i x * b i x + a x * (Δ χ) x)) =
      χ x * t^2 * ((Δ u) (t • x) - (Δ u) 0) +
        2 * ∑ i, slope χ i x * t * (slope u i (t • x) - b i x * t) +
        (Δ χ) x * (u (t • x) - u 0 - a x * t^2) := by
    have : ∑ i, slope χ i x * t * (slope u i (t • x) - b i x * t) =
        ∑ i, slope χ i x * (t * slope u i (t • x)) - t^2 * ∑ i, slope χ i x * b i x := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [hi]
  by_cases hx : ‖x‖ ≤ 1
  · rw [disk_one hx,mul_one]
    have e1 : |χ x * t^2 * ((Δ u) (t • x) - (Δ u) 0)| ≤ X * D * t^4 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hX x) (sq_nonneg t)) (hD x t hx h0 h1)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e2 : |∑ i, slope χ i x * t * (slope u i (t • x) - b i x * t)| ≤
        (∑ i, Z i * B i) * t^4 := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg h0]
      have hZ' := pZ i
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (hZ i x) h0) (hB i x t hx h0 h1)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have e3 : |(Δ χ) x * (u (t • x) - u 0 - a x * t^2)| ≤ Y * A * t^4 := by
      rw [abs_mul]
      exact (mul_le_mul (hY x) (hA x t hx h0 h1) (abs_nonneg _) pY).trans_eq (by ring)
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul 2,abs_two]
    linarith
  · have hn : x ∉ tsupport χ := fun h => hx (mem_closedBall_zero_iff.mp
      (closure_minimal (fun y hy => mem_closedBall_zero_iff.mpr (hs y hy))
        Metric.isClosed_closedBall h))
    have h2 (i : Fin 3) : slope χ i x = 0 := by
      unfold Propagate.slope
      rw [image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)]
      rfl
    simp [image_eq_zero_of_notMem_tsupport hn,laplacian_support hn,h2,disk_zero (not_le.mp hx)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
