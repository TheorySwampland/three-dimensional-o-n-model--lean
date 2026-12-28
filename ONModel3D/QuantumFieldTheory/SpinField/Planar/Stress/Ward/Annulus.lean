module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Taylor

/-! Flux differences are volume integrals over a compact annulus. Only
separated conservation is used, and the velocity can be noncompact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux

open QFTInfra.CFT
open Fixed.Construction.Response (transpose_integrable integrable_weight)

variable {n j k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x p : Point 2} {y : Config 2 n} {u : Point 2 → ℝ}

/-- The difference of two smooth gates, with sign from coarse to fine. -/
def band (j k : ℕ) (p : Point 2) := gate j p - gate k p

theorem band_smooth (j k : ℕ) (p : Point 2) : ContDiff ℝ ∞ (band j k p) :=
  (gate_smooth j p).sub (gate_smooth k p)

theorem band_support (hjk : j ≤ k) (p : Point 2) :
    tsupport (band j k p) ⊆ Metric.closedBall p (2 * width j) \ {p} := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have hs : tsupport (band j k p) ⊆ Metric.closedBall p (2 * width j) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      refine Metric.mem_closedBall.mpr (le_of_not_gt fun h => hz ?_)
      have h' := (mul_le_mul_of_nonneg_left (width_antitone hjk)
        (by norm_num : (0:ℝ) ≤ 2)).trans h.le
      simp only [band, Pi.sub_apply, gate_one h.le, gate_one h', sub_self]
    exact hs hx
  · rintro rfl
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    filter_upwards [gate_near j x, gate_near k x] with z hj hk
    simp only [band, Pi.sub_apply, hj, hk, sub_self, Pi.zero_apply]

theorem band_compact (hjk : j ≤ k) (p : Point 2) : HasCompactSupport (band j k p) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    ((band_support hjk p).trans Set.sdiff_subset)

theorem Apart.band_distinct (h : Apart j y) (hjk : j ≤ k) (i : Fin n)
    (hx : x ∈ tsupport (band j k (y i))) : Function.Injective (Fin.cons x y) := by
  obtain ⟨hball, hne⟩ := band_support hjk (y i) hx
  refine Fin.cons_injective_iff.mpr ⟨?_, h.injective⟩
  rintro ⟨t,ht⟩
  by_cases hit : i = t
  · subst t
    exact hne ht.symm
  have hv := h.other hit hball
  rw [ht, dist_self] at hv
  exact (mul_pos (by norm_num) (width_pos j)).le.not_gt hv

/-- No boundary term occurs in a compactly supported smooth test whose
topological support avoids all magnetic points. -/
theorem null_flux (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (b : Fin 3)
    {φ : Point 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ x ∈ tsupport φ, Function.Injective (Fin.cons x y)) :
    (∫ x, ∑ a : Fin 3, entry G l y a b x * fderiv ℝ φ x (Pi.single a 1)) = 0 := by
  have ht (a : Fin 3) := transpose_integrable (F := entry G l y a b)
    (Pi.single a (1 : ℝ)) hφ hc
    (fun z hz => entry_smooth hg l (hs z hz) a b)
  rw [integral_finsetSum _ (fun a _ => (ht a).1)]
  simp only [(ht _).2.2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun a _ => (ht a).2.1), neg_eq_zero]
  have he (x : Point 2) :
      ∑ a : Fin 3, fderiv ℝ (entry G l y a b) x (Pi.single a 1) * φ x = 0 := by
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [entry_divergence hg.stress l (hs x hx), zero_mul]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  simp only [he, integral_zero]

theorem band_entry_integrable (hg : G.IsConformal (fun _ => Δ))
    (h : Apart j y) (hjk : j ≤ k) (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    Integrable (fun x => entry G l y a b x * band j k (y i) x) :=
  integrable_weight (band_smooth _ _ _).continuous (band_compact hjk _)
    fun _ hz => (entry_smooth hg l (h.band_distinct hjk i hz) a b).continuousAt

theorem mode_sub (hg : G.IsConformal (fun _ => Δ)) (h : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) (hu : ContDiff ℝ ∞ u) :
    mode G l j y i b u - mode G l k y i b u =
      ∫ x, ∑ a : Fin 3, entry G l y a b x * (band j k (y i) x *
        fderiv ℝ u x (Pi.single a 1)) := by
  let φ := fun x => band j k (y i) x * u x
  have hm := band_smooth j k (y i)
  have hc := band_compact hjk (y i)
  have ht := null_flux hg l b (hm.mul hu) hc.mul_right
    (fun _ hz => h.band_distinct hjk i (tsupport_mul_subset_left hz))
  have eq (x : Point 2) :
      (∑ a : Fin 3, entry G l y a b x * fderiv ℝ φ x (Pi.single a 1)) =
        traction G l j y i b x * u x - traction G l k y i b x * u x +
          ∑ a : Fin 3, entry G l y a b x * (band j k (y i) x *
            fderiv ℝ u x (Pi.single a 1)) := by
    simp only [φ, fderiv_fun_mul (hm.differentiable (by simp) x)
      (hu.differentiable (by simp) x), add_apply, smul_apply, smul_eq_mul, traction,
      Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [band, fderiv_sub ((gate_smooth _ _).differentiable (by simp) x)
      ((gate_smooth _ _).differentiable (by simp) x), sub_apply]
    ring
  have hi (a : Fin 3) : Integrable (fun x => entry G l y a b x *
      (band j k (y i) x * fderiv ℝ u x (Pi.single a 1))) :=
    integrable_weight (hm.continuous.mul
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)) hc.mul_right
      fun _ hz => (entry_smooth hg l (h.band_distinct hjk i
        (tsupport_mul_subset_left hz)) a b).continuousAt
  have h₁ := traction_integrable hg h l i b hu.continuous
  have h₂ := traction_integrable hg (h.mono hjk) l i b hu.continuous
  change (∫ x, ∑ a : Fin 3, entry G l y a b x * fderiv ℝ φ x (Pi.single a 1)) = 0 at ht
  simp only [eq] at ht
  rw [integral_add (h₁.sub' h₂) (integrable_finsetSum _ fun a _ => hi a),
    integral_sub h₁ h₂] at ht
  unfold mode
  linarith only [ht]

theorem translation_eq (hg : G.IsConformal (fun _ => Δ)) (h : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3) :
    translation G l i b j y = translation G l i b k y := by
  apply sub_eq_zero.mp
  rw [translation, translation, mode_sub hg h hjk l i b contDiff_const]
  simp

theorem affine_sub (hg : G.IsConformal (fun _ => Δ)) (h : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    affine G l i a b j y - affine G l i a b k y =
      ∫ x, entry G l y a b x * band j k (y i) x := by
  let L : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  let u (x : Point 2) := L x - (y i) a
  have hu : ContDiff ℝ ∞ u := L.contDiff.sub contDiff_const
  have hd (x : Point 2) : fderiv ℝ u x = L := by
    exact (L.hasFDerivAt.sub_const _).fderiv
  change mode G l j y i b u - mode G l k y i b u = _
  rw [mode_sub hg h hjk l i b hu]
  simp [hd, L, Pi.single_apply, mul_ite]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
