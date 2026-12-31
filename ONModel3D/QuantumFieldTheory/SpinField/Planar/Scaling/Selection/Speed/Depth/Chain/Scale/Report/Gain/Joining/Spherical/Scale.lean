module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Choose the two strictly separating spheres on the discrete radial grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Recovery.Smooth.Exterior Network.Flow Decorrelation

variable {B a t : ℝ}

theorem gap_scale (hB : 2 < B) (ha : 0 < a) (ht : B^2 * a ≤ t) :
    ∃ n : ℕ, t ≤ B^(n+3) * a ∧ ∃ r R : Spacing,
      2*a < r.val ∧ R.val < t ∧ r.val = R.val * (B⁻¹ ^ n) := by
  have h₁ := one_lt_two.trans hB
  have hb := zero_lt_one.trans h₁
  have hd := mul_pos (pow_pos hb 2) ha
  obtain ⟨n,hp,hq⟩ := exists_nat_pow_near ((one_le_div hd).mpr ht) h₁
  refine ⟨n,?_,⟨B*a,mul_pos hb ha⟩,⟨B*a*B^n,mul_pos (mul_pos hb ha) (pow_pos hb n)⟩,
    mul_lt_mul_of_pos_right hB ha,?_,?_⟩
  · have h := (div_lt_iff₀ hd).mp hq
    rw [← mul_assoc,← pow_add] at h
    exact h.le
  · change B*a*B^n < t
    refine lt_of_lt_of_le ?_ ((le_div_iff₀ hd).mp hp)
    rw [mul_comm (B*a),← mul_assoc,← mul_assoc,← pow_add,← pow_succ]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ h₁ (Nat.lt_succ_self _)) ha
  · rw [inv_pow]
    exact (mul_inv_cancel_right₀ (pow_pos hb n).ne' _).symm

private theorem unit_memLp {X : Field 2 → ℝ} {D : Set (Point 2)}
    (hm : Measurable[information D] X) (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    MemLp X 2 Q.toMeasure := by
  refine MemLp.of_bound (hm.mono (information_le _) le_rfl).aestronglyMeasurable 1
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (hx ω).1]
  exact (hx ω).2

variable {ι : Type*} {f : ι → Hall K Δ} {L : ℝ} {G : Reference.Source}

theorem paired (s : Data Q K Δ) (hreg : Reference.Generates G Q)
    (hB : 2 < B) (hf : ∀ i, Cut.Bounded (Test s) L (f i)) :
    Paired Q B (radial K Δ B) (vacuum K Δ) f L := by
  intro a t X Y ht hx hy hu hv
  have h₁ := one_lt_two.trans hB
  obtain ⟨n,hn,r,R,hr,hR,he⟩ := gap_scale hB (add_pos_of_pos_of_nonneg one_pos
    (Nat.cast_nonneg a)) ht
  have hX := unit_memLp (Q := Q) hx hu
  have hY := unit_memLp (Q := Q) hy hv
  have hi : hX.toLp X ∈ Inner Q 0 r := by
    refine region_le s.products (U := core (1+(a:ℝ))) 0 r ?_
      (region hreg (isClosed_le continuous_norm continuous_const) hX hx)
    intro x hx'
    rw [sub_zero]
    exact lt_of_le_of_lt ((Collision.Ring.radius_le_two_norm x).trans
      (mul_le_mul_of_nonneg_left hx' zero_le_two)) hr
  have ho : hY.toLp Y ∈ Outer s 0 R := by
    refine Current.Lattice.Unique.regionSpace_le_outer s.products Δ (U := outside t) 0 R ?_
      (region hreg (isClosed_le continuous_const continuous_norm) hY hy)
    intro y hy'
    rw [sub_zero]
    exact hR.trans_le (le_trans hy' (Collision.norm_le_radius y))
  let P : Inner Q 0 r := ⟨_,hi⟩
  let F : Outer s 0 R := ⟨_,ho⟩
  refine ⟨n,hn,_,_,read_inside s h₁ hf P hX.coeFn_toLp hu,
    read_outside s h₁ hf F hY.coeFn_toLp hv,?_⟩
  rw [cross_power s h₁ he P F]
  exact inner_ae hX.coeFn_toLp hY.coeFn_toLp

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
