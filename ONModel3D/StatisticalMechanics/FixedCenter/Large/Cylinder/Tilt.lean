module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rotation
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Bound
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The angular curvature of two surface fields. A linear angle between the
marked layers turns it into the curvature of the constant rotation,
center-plane/tilt-cost.md, lines 9–15 and 38–60 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}


/-- The quadratic lower bound for the pressure increase of an imaginary
rotation in the plane which contains a nonnegative field. -/
def QuadraticLower (N : ℕ+) (i j : Fin N) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ) (h : I → ℝ) (a : E → ℝ),
    (∀ e, 0 ≤ J e) → (∀ x, 0 ≤ h x) →
      curvature u v J i j (fun σ => exchange u v J σ + projection h i σ) a / 2 ≤
        gain u v J i j (fun σ => exchange u v J σ + projection h i σ) a

section Graph

variable {I E : Type} [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ)

theorem inner_generator (s t : Spin N) :
    ⟪s.val, (generator j i).op t.val⟫_ℝ = wedge i j s t := by
  rw [generator, Infrared.planeGenerator_apply, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right]
  simp only [PhaseDiagram.Length.pole, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, map_one, conj_trivial, one_mul, wedge]
  ring

theorem generator_inner (h : i ≠ j) (s t : Spin N) :
    ⟪(generator j i).op s.val, (generator j i).op t.val⟫_ℝ = contact i j s t := by
  have hi (x : SpinSpace N) (k : Fin N) : ⟪x, PhaseDiagram.Length.pole k⟫_ℝ = x k := by
    simp [PhaseDiagram.Length.pole, EuclideanSpace.inner_single_right]
  have ho (s : Spin N) : (generator j i).op s.val =
      s.val j • PhaseDiagram.Length.pole i - s.val i • PhaseDiagram.Length.pole j := by
    rw [generator, Infrared.planeGenerator_apply, real_inner_comm, hi, real_inner_comm, hi]
  have h1 : (PhaseDiagram.Length.pole i : SpinSpace N) i = 1 := by
    rw [PhaseDiagram.Length.pole_apply, ite_eq_left rfl]
  have h2 : (PhaseDiagram.Length.pole j : SpinSpace N) j = 1 := by
    rw [PhaseDiagram.Length.pole_apply, ite_eq_left rfl]
  have h3 : (PhaseDiagram.Length.pole i : SpinSpace N) j = 0 := by
    rw [PhaseDiagram.Length.pole_apply, ite_eq_right h.symm]
  have h4 : (PhaseDiagram.Length.pole j : SpinSpace N) i = 0 := by
    rw [PhaseDiagram.Length.pole_apply, ite_eq_right h]
  rw [ho t, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hi, hi, ho s]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, h3, h4, contact]
  ring

/-- Reflection of one coordinate. -/
def mirror (j : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem mirror_self (j : Fin N) (x : SpinSpace N) : mirror j x j = -x j := by
  simp [mirror]

theorem mirror_other {j k : Fin N} (h : k ≠ j) (x : SpinSpace N) : mirror j x k = x k := by
  simp [mirror, h]

/-- The mean of a coordinate without a field vanishes. -/
theorem mean_free (h : i ≠ j) (f g : I → ℝ) :
    mean (fun σ => exchange (N := N) u v J σ + projection f i σ) (projection g j) = 0 := by
  let Q : (I → Spin N) ≃ₜ (I → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin (mirror j)
  have hQ : MeasurePreserving Q (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin (mirror j)) fun _ => rotateSpin_measurePreserving _
  have he (σ : I → Spin N) : exchange (N := N) u v J (Q σ) + projection f i (Q σ) =
      exchange u v J σ + projection f i σ := by
    congr 1
    · exact Finset.sum_congr rfl fun e _ => congrArg (J e * ·) ((mirror j).inner_map_map _ _)
    · exact Finset.sum_congr rfl fun x _ => congrArg (f x * ·) (mirror_other h _)
  have hp (σ : I → Spin N) : projection g j (Q σ) = -projection g j σ := by
    unfold projection
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change g x * mirror j (σ x).val j = -(g x * (σ x).val j)
    rw [mirror_self]
    ring
  have hi := hQ.integral_comp Q.measurableEmbedding (fun σ : I → Spin N =>
    projection g j σ * Real.exp (exchange u v J σ + projection f i σ))
  simp only [he, hp, neg_mul, integral_neg] at hi
  rw [mean, show ∫ σ, projection g j σ * Real.exp (exchange u v J σ + projection f i σ)
    ∂prior I N = 0 by linarith only [hi], zero_div]

/-- The surface covariance times both fields is the curvature of a table which
is a gradient of an angle equal to one and zero on the two surfaces. -/
theorem covariance_eq (h : i ≠ j) {f g r : I → ℝ} (hf : ∀ x, r x * f x = f x)
    (hg : ∀ x, r x * g x = 0) {a : E → ℝ} {c : ℝ}
    (ha : ∀ e, J e * (r (u e) - r (v e)) = J e * (c * a e)) (t s : ℝ) :
    t * s * covariance (LayerBridge.Capacity.field u v J i f g t s 0) (projection f j) (projection g j) =
      c^2 * curvature u v J i j (LayerBridge.Capacity.field u v J i f g t s 0) a := by
  let H := LayerBridge.Capacity.field (N := N) u v J i f g t s 0
  have hz : Continuous (0 : (I → Spin N) → ℝ) := continuous_const
  have hfix : Fixed j i (0 : (I → Spin N) → ℝ) := fun _ _ _ => rfl
  have hh : Continuous H := continuous_field u v J i f g t s hz
  have hc := continuous_current u v J j i r
  have hr := continuous_response u v J j i r
  have hd := changes_local u v J h.symm t s hfix hf hg
  have hq := capacity_identity hh (continuous_projection f i) (continuous_projection f j)
    (continuous_projection g j) hc hr (changes_global u v J h.symm f g t s hfix)
    (changes_local_transverse h.symm (f := f) (r := fun _ => 1) (by simp)) hd
    (changes_local_transverse h.symm hf) (changes_current u v J j i r)
  have hH : H = fun σ => exchange u v J σ + projection (fun x => t * f x + s * g x) i σ := by
    funext σ
    simp only [H, LayerBridge.Capacity.field, projection, Pi.zero_apply, add_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]
  have hfree : mean H (projection f j) = 0 := by
    rw [hH]
    exact mean_free u v J h _ f
  have hcur : mean H (current u v J j i r) = 0 := by
    have h1 : mean H (fun σ => t * projection f j σ - current u v J j i r σ) = 0 :=
      mean_derivative_zero hh (((continuous_projection f j).const_mul t).sub hc) hd
    rw [mean_sub H ((continuous_projection f j).const_mul t) hc hh, mean_const_mul, hfree,
      mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  have h1 : current (N := N) u v J j i r = fun σ => c * flow u v J i j a σ := by
    funext σ
    simp only [current, flow, Finset.mul_sum, inner_generator]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ha]
    ring
  have h2 : response (N := N) u v J j i r = fun σ => c^2 * cost u v J i j a σ := by
    funext σ
    simp only [response, Large.cost, Finset.mul_sum, generator_inner h]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h3 : J e * (r (u e) - r (v e))^2 = c^2 * (J e * a e^2) := by
      rcases eq_or_ne (J e) 0 with h0 | h0
      · rw [h0]
        ring
      · rw [mul_left_cancel₀ h0 (ha e)]
        ring
    rw [h3]
    ring
  rw [hq, covariance, hcur, mul_zero, sub_zero, h1, h2, mean_const_mul]
  have h4 : (fun σ => c * flow u v J i j a σ * (c * flow u v J i j a σ)) =
      fun σ : I → Spin N => c^2 * flow u v J i j a σ^2 := by
    funext σ
    ring
  rw [h4, mean_const_mul, ← mul_sub]
  rfl

end Graph

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
