module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Detection

/-! The two oriented four-leg coefficients are integrable separately.
Their arithmetic mean is the quadratic part of the radial insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction hiding radius
open Stress.Geometry Stress.Insertion.Radial Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic)
open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ s : ℝ}
    (p : Profile K Δ) (hu : Δ ≤ 3/4) (W : Window s) {κ : Location → ℝ} (hκ : Continuous κ)

def order (u : Location × Location) (b : Bool) : Copies K Δ →L[ℝ] Copies K Δ :=
  Double.both (p.insert s (signs4 b) le_rfl (four u))
    (p.insert s (signs4 (!b)) le_rfl (four u))

private theorem order_bound {M : ℝ} (hM : 1 ≤ M) (he : ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M)
    (b : Bool) {u : Location × Location} (hw : u ∈ W.clear) :
    ‖order p (s := s) u b‖ ≤ rate Δ (4*M)^8 * (cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2) := by
  have hp := W.quad hw.1 hw.2
  have h := p.product_bound hM hp (he _ hw.1.1.1 _ hw.1.1.2) (he _ hw.1.1.1 _ hw.1.2.2)
    (he _ hw.1.2.1 _ hw.1.1.2) (he _ hw.1.2.1 _ hw.1.2.2)
    (p.action (hp.slice (signs4 true)) le_rfl) (p.action (hp.slice (signs4 false)) le_rfl)
  rw [order,p.insert_eq _ _ hp,p.insert_eq _ _ hp]
  refine (Double.both_bound _ _).trans ?_
  cases b
  · rw [Bool.not_false,mul_comm]
    exact h
  exact h

private theorem order_continuous (b : Bool) (v : Copies K Δ) :
    ContinuousOn (fun u => order p (s := s) u b v) W.clear := by
  intro u h
  have hw : ∀ᶠ u' in 𝓝[W.clear] u, Place s (four u') :=
    eventually_mem_nhdsWithin.mono fun _ hu => W.quad hu.1 hu.2
  have hp := W.quad h.1 h.2
  obtain ⟨⟨C,hC⟩,hL⟩ := p.moving (signs4 b) le_rfl hw hp continuous_four.continuousWithinAt
  obtain ⟨⟨D,hD⟩,hR⟩ := p.moving (signs4 (!b)) le_rfl hw hp continuous_four.continuousWithinAt
  apply Double.both_limit (C := C*D) ?_ hL hR v
  filter_upwards [hC,hD] with j hj hj'
  exact mul_le_mul hj hj' (norm_nonneg _) ((norm_nonneg (p.insert s (signs4 b) le_rfl (four j))).trans hj)

include hκ hu in
private theorem order_integrable (x y : Copies K Δ) (b : Bool) :
    IntegrableOn (fun u : Location × Location =>
      (κ u.1 * κ u.2) * ⟪x,order p (s := s) u b y⟫_ℝ) W.clear := by
  obtain ⟨M,hM,he⟩ := W.edge_bound Δ
  have ht : Continuous (fun u : Location × Location => κ u.1 * κ u.2) :=
    (hκ.comp continuous_fst).mul (hκ.comp continuous_snd)
  obtain ⟨C,hC⟩ := W.square_compact.exists_bound_of_continuousOn ht.continuousOn
  have hi := pair_integrable (lt_trans (by norm_num) p.lower) hu _ _ W.compact_left W.compact_right
  have h := average_weighted (order p (s := s) · b) (fun u => κ u.1 * κ u.2)
    (fun u => rate Δ (4*M)^8 * (cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2))
    (M := C) W.clear_measurable ((hi.mono_set Set.inter_subset_left).const_mul _)
    (fun _ h => order_bound p W hM he b h) ht.continuousOn
    (fun u h => (Real.norm_eq_abs _).symm.trans_le (hC u h.1)) (order_continuous p W b)
  simpa only [IntegrableOn,smul_apply,real_inner_smul_right] using Integrable.const_inner (𝕜 := ℝ) x (h.apply_integrable y)

theorem cylinder_eq (x : Magnetic K Δ) (hs : UnitRadius s) (a : Sheet) (t : ℝ) :
    cylinder (Lattice.Zone.ofWindow W) (κ := κ) x a.q t (s • a.z) =
      ⟪Double.wedge (vacuum K Δ) x,p.insertion hu W hκ t
        (Double.wedge (vacuum K Δ) (a.value K Δ))⟫_ℝ := by
  let X := Double.wedge (vacuum K Δ) x
  let Y := Double.wedge (vacuum K Δ) (a.value K Δ)
  have h₁ := (p.first_integral W hκ).entry X Y
  have h₂ := (p.second_integral hu W hκ).entry X Y
  have hl : (∫ u in W.site, κ u * entry x ![true,false] ![true,false] a.q (two u) (s • a.z)) =
      ∫ u in W.site, ⟪X,p.first s κ u Y⟫_ℝ := by
    refine setIntegral_congr_fun W.site_compact.measurableSet fun u hh => ?_
    rw [entry,alternate_insert p (W.pair hh) _ _ (by decide),Profile.first,Profile.linear,
      Profile.point,smul_apply,real_inner_smul_right]
  have hr (b : Bool) :
      (∫ u in W.clear, (κ u.1 * κ u.2) *
        entry x (signs4 b) (signs4 (!b)) a.q (four u) (s • a.z)) =
      ∫ u in W.clear, (κ u.1 * κ u.2) * ⟪X,order p (s := s) u b Y⟫_ℝ := by
    refine setIntegral_congr_fun W.clear_measurable fun u hh => ?_
    rw [entry,alternate_insert p (W.quad hh.1 hh.2) _ _ le_rfl,order]
  have hm : (1/2:ℝ) * ((∫ u in W.clear, (κ u.1 * κ u.2) * ⟪X,order p (s := s) u true Y⟫_ℝ) +
      ∫ u in W.clear, (κ u.1 * κ u.2) * ⟪X,order p (s := s) u false Y⟫_ℝ) =
      ∫ u in W.clear, ⟪X,p.second s κ u Y⟫_ℝ := by
    rw [← integral_add (order_integrable p hu W hκ X Y true) (order_integrable p hu W hκ X Y false),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [Profile.second,Profile.quadratic,Profile.mixture,Double.mixed,order,
      Bool.not_true,Bool.not_false,smul_apply,add_apply,real_inner_smul_right,inner_add_right]
    ring
  change _ = ⟪X,p.insertion hu W hκ t Y⟫_ℝ
  rw [Profile.insertion,series,add_apply,add_apply,inner_add_right,inner_add_right,
    smul_apply,smul_apply,real_inner_smul_right,real_inner_smul_right,h₁,h₂,
    Double.both_wedge,flow_vacuum p.geometry hs,← point_flow p.geometry hs]
  unfold cylinder
  change _ + (2*t) * (∫ u in W.site, _) + (t^2 * (1/2:ℝ)) *
    ((∫ u in W.clear, _) + ∫ u in W.clear, _) = _
  rw [hl,mul_assoc (t^2),← hm,← hr true,← hr false]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
