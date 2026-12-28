module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Smear

/-!
# The angle of a radial cap

A cap profile of the squared distance to a center is a smooth angle with
compact support. Its gradient lives in the shell and is constant along
each sphere, up to the direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation Filter Stress.Geometry
open Current.Insertion (slope capSlope)
open scoped Topology ContDiff

variable {n : ℕ} {x : Config 2 n} {c : Point 2} {r w : ℝ}

/-- The sphere is nondegenerate and avoids all insertions. -/
structure Avoids (x : Config 2 n) (c : Point 2) (r : ℝ) : Prop where
  positive : 0 < r
  off : ∀ k, radius (x k - c) ≠ r

theorem Avoids.cons_injective' (h : Avoids x c r) (hx : Function.Injective x) {u : Point 2}
    (hu : radius (u - c) = r) : Function.Injective (Fin.cons u x : Config 2 (n + 1)) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => h.off k (hk ▸ hu), hx⟩

theorem Avoids.gap (h : Avoids x c r) :
    ∃ w, 0 < w ∧ w < r ∧ ∀ k, w < |radius (x k - c) - r| := by
  have he : ∀ᶠ w : ℝ in 𝓝[>] 0, w < r ∧ ∀ k, w < |radius (x k - c) - r| :=
    eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds h.positive).and
      (eventually_all.mpr fun k => eventually_lt_nhds
        (abs_pos.mpr (sub_ne_zero.mpr (h.off k)))))
  obtain ⟨w, hw, h₀⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨w, h₀, hw.1, hw.2⟩

/-- The radial angle of a cap. -/
def capAngle (θ : ℝ → ℝ) (c : Point 2) (p : Point 2) : ℝ := θ (radius (p - c) ^ 2)

theorem capAngle_smooth {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (c : Point 2) :
    ContDiff ℝ ∞ (capAngle θ c) := by
  have hq : ContDiff ℝ ∞ fun p : Point 2 => radius (p - c) ^ 2 := by
    simp only [radius_sq, dotProduct]
    fun_prop
  exact hθ.comp hq

theorem slope_capAngle {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (c : Point 2) (i : Fin 3)
    (p : Point 2) : slope (capAngle θ c) i p = capSlope θ i (p - c) := by
  have hf := ((capAngle_smooth hθ c).differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • (Pi.single i 1 : Point 2)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : Point 2)).const_add p
  have h₁ : HasDerivAt (fun t : ℝ => capAngle θ c (p + t • (Pi.single i 1 : Point 2)))
      (slope (capAngle θ c) i p) 0 := by
    have hf' : HasFDerivAt (capAngle θ c) (fderiv ℝ (capAngle θ c) p)
        (p + (0 : ℝ) • (Pi.single i 1 : Point 2)) := by simpa using hf
    exact hf'.comp_hasDerivAt 0 hl
  have he (t : ℝ) : radius (p + t • (Pi.single i 1 : Point 2) - c) ^ 2 =
      radius (p - c) ^ 2 + t * (2 * (p - c) i) + t ^ 2 := by
    rw [show p + t • (Pi.single i 1 : Point 2) - c = (p - c) + t • Pi.single i 1 by abel,
      radius_sq, radius_sq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      single_dotProduct, dotProduct_single, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul]
    ring
  have hin : HasDerivAt (fun t : ℝ => radius (p - c) ^ 2 + t * (2 * (p - c) i) + t ^ 2)
      (2 * (p - c) i) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (p - c) i)).const_add
      (radius (p - c) ^ 2)).add (hasDerivAt_pow 2 (0 : ℝ))
    exact HasDerivAt.congr_deriv
      (f := fun t : ℝ => radius (p - c) ^ 2 + t * (2 * (p - c) i) + t ^ 2) h (by simp)
  have hθ' : HasDerivAt θ (deriv θ (radius (p - c) ^ 2))
      (radius (p - c) ^ 2 + 0 * (2 * (p - c) i) + 0 ^ 2) := by
    simpa using (hθ.differentiable (by simp) (radius (p - c) ^ 2)).hasDerivAt
  have h₂ := hθ'.comp 0 hin
  refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  exact congrArg θ (he t)

theorem cap_gradient {θ : ℝ → ℝ} (hw : 0 ≤ w) (hw' : w < r) (hθ : IsCap r w θ)
    (i : Fin 3) {p : Point 2} (hp : w < |radius (p - c) - r|) :
    slope (capAngle θ c) i p = 0 := by
  rw [slope_capAngle hθ.smooth]
  rcases (show 0 ≤ radius (p - c) from Real.sqrt_nonneg _).eq_or_lt with h₀ | h₀
  · have hz : p - c = 0 := by
      by_contra hn
      exact (radius_pos hn).ne h₀
    rw [capSlope, hz]
    simp
  · rw [capSlope, hθ.deriv_zero hw hw' h₀ hp, zero_mul]

theorem capAngle_compact {θ : ℝ → ℝ} (hw : 0 ≤ w) (hr : 0 < r) (hθ : IsCap r w θ)
    (c : Point 2) : HasCompactSupport (capAngle θ c) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r + w))
    fun p hp => ?_
  by_contra h
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
  refine hp (hθ.outer _ ?_)
  exact pow_le_pow_left₀ (by linarith) (h.le.trans (Current.Insertion.radius_ge _)) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
