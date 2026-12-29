module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Inversion

/-!
# Conformal motions of a magnetic pair

A similarity and the unit inversion send a short symmetric pair to a
short symmetric pair. The new center, direction and width converge to
the image of the center, the turned direction and zero. The product of
the local scale factors at the two ends is the squared ratio of widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Function Filter
open scoped Topology

open Stress.Geometry (radius_mulVec radius_pos reflection_orthogonal)
open Stress.Inversion (product center orient width product_pos product_zero continuous_product
  eventually_ne endpoint_plus endpoint_minus orient_unit)

/-- A map of points on a domain, with its orthogonal frame and its scale
factor, which carries short symmetric pairs to short symmetric pairs. -/
structure Motion (τ : Point 2 → Point 2) (A : Point 2 → Frame 2) (r : Point 2 → ℝ)
    (D : Set (Point 2)) : Prop where
  orthogonal : ∀ y ∈ D, (A y).transpose * A y = 1
  positive : ∀ y ∈ D, 0 < r y
  injective : Set.InjOn τ D
  pair : ∀ y ∈ D, ∀ v : Point 2, radius v = 1 → ∃ (c u : ℝ → Point 2) (w : ℝ → ℝ),
    Tendsto c (𝓝[>] 0) (𝓝 (τ y)) ∧ Tendsto u (𝓝[>] 0) (𝓝 ((A y).mulVec v)) ∧
    Tendsto w (𝓝[>] 0) (𝓝[>] 0) ∧ Tendsto (fun h => w h / h) (𝓝[>] 0) (𝓝 (r y)) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), radius (u h) = 1 ∧ (y - h • v ∈ D ∧ y + h • v ∈ D) ∧
      τ (y - h • v) = c h - w h • u h ∧ τ (y + h • v) = c h + w h • u h ∧
      r (y - h • v) * r (y + h • v) = (w h / h) ^ 2

theorem similarity {Q : Frame 2} (hQ : Q.transpose * Q = 1) {s : ℝ} (hs : 0 < s) (b : Point 2) :
    Motion (fun y => s • Q.mulVec y + b) (fun _ => Q) (fun _ => s) Set.univ where
  orthogonal _ _ := hQ
  positive _ _ := hs
  injective := by
    intro x _ y _ hxy
    have h₁ : Q.mulVec x = Q.mulVec y :=
      smul_right_injective (Point 2) hs.ne' (add_right_cancel hxy)
    have h₂ := congrArg Q.transpose.mulVec h₁
    simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h₂
  pair y _ v hv := by
    refine ⟨fun _ => s • Q.mulVec y + b, fun _ => Q.mulVec v, fun h => s * h,
      tendsto_const_nhds, tendsto_const_nhds, ?_, ?_, ?_⟩
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
          (s := Set.Ioi 0))).const_mul s
        rw [mul_zero] at h
        exact h
      · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hs hh
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (mul_div_cancel_right₀ s (ne_of_gt hh)).symm
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine ⟨(radius_mulVec hQ v).trans hv, ⟨trivial, trivial⟩, ?_, ?_, ?_⟩
      · simp only [Matrix.mulVec_sub, Matrix.mulVec_smul]
        module
      · simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        module
      · rw [mul_div_cancel_right₀ s (ne_of_gt hh), pow_two]

theorem inversion : Motion QFTInfra.CFT.inversion reflection (fun y => (radius y ^ 2)⁻¹) {0}ᶜ where
  orthogonal _ hy := reflection_orthogonal hy
  positive _ hy := inv_pos.mpr (pow_pos (radius_pos hy) 2)
  injective := Set.injOn_iff_injective.mpr
    (Current.Primary.inversion_injective Subtype.val_injective fun y => y.2)
  pair y hy v hv := by
    have hy' : y ≠ 0 := hy
    have hr := radius_pos hy'
    refine ⟨center y v, orient y v, width y v,
      (Current.Primary.center_tendsto hy' v).mono_left nhdsWithin_le_nhds,
      (Current.Primary.orient_tendsto hy' v).mono_left nhdsWithin_le_nhds,
      Current.Primary.width_tendsto hy' v, ?_, ?_⟩
    · have hp : Tendsto (product y v) (𝓝[>] 0) (𝓝 (radius y ^ 2)) := by
        rw [← product_zero y v]
        exact ((continuous_product y v).tendsto 0).mono_left nhdsWithin_le_nhds
      refine (hp.inv₀ (pow_ne_zero 2 hr.ne')).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := ne_of_gt hh
      rw [width, div_right_comm, div_self hh', one_div]
    · filter_upwards [self_mem_nhdsWithin, eventually_ne hy' v] with h hh hn
      have hh' : h ≠ 0 := ne_of_gt hh
      refine ⟨orient_unit hv hh hn.1 hn.2, ⟨hn.2, hn.1⟩, endpoint_minus hv hn.1 hn.2,
        endpoint_plus hv hn.1 hn.2, ?_⟩
      rw [width, div_right_comm, div_self hh', one_div, product, ← mul_inv, ← mul_pow, inv_pow,
        mul_comm (radius (y - h • v))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
end
