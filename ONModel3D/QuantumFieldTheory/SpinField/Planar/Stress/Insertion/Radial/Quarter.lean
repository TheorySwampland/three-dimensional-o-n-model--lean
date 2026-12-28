module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A vector changing sign under a quarter turn has no energy strictly
below one. Dilation on this sector thus gains any subunit power, even
without a discrete energy expansion. -/

open Real

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem turn_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (θ : ℝ) (hx : x ∈ Band G Δ p) : turn G Δ i j θ x ∈ Band G Δ p := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨C,hC⟩ := hu.bound
  refine ⟨fun r => turn G Δ i j θ (u r),⟨?_,C,?_⟩,rfl⟩
  · intro a b ha hb'
    rw [← turn_flow hc hb ha h,hu.agrees a b ha hb']
  intro r hr
  rw [turn_isometry hc h]
  exact hC r hr

theorem turn_period (hc : G.IsConformal (fun _ => Δ)) (h : i ≠ j) (x : Space G Δ) :
    turn G Δ i j (2 * π) x = x := by
  have he : turn G Δ i j (2 * π) = ContinuousLinearMap.id ℝ (Space G Δ) := by
    apply clm_ext_vector
    intro a
    rw [vector_eq_state,turn_state hc h _ _ a.good,ContinuousLinearMap.id_apply]
    simp [plane,Function.comp_def,Real.cos_two_pi,Real.sin_two_pi]
  rw [he,ContinuousLinearMap.id_apply]

theorem low_quarter_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (hp : p < 1) (hx : x ∈ Band G Δ p) (he : turn G Δ i j (π/2) x = -x) :
    x = 0 := by
  have hu := transverse_bound hc hb
  let f := fun θ => ⟪turn G Δ i j θ x,x⟫_ℝ
  let g := fun θ => ⟪turn G Δ i j θ (angularVelocity G Δ i j x),x⟫_ℝ
  have hd (θ) : HasDerivAt f (g θ) θ := by
    have hv := (turn_at hc h (velocity_deriv hc hb hu h hx) θ).inner ℝ (hasDerivAt_const θ x)
    rw [inner_zero_right,zero_add] at hv
    exact hv
  have hg (θ) : ‖g θ‖ ≤ ‖x‖^2 := by
    have ha := low_speed hc hb hu h hx (turn_band hc hb h (-θ) hx) hp
    rw [turn_isometry hc h] at ha
    unfold g
    rw [Real.norm_eq_abs,turn_adjoint hc h]
    linarith only [ha]
  have hy := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_hs : s ∈ Set.Icc (0:ℝ) (π/2)) => (hd s).hasDerivWithinAt)
    (fun s _ => hg s) (π/2) (Set.right_mem_Icc.mpr (half_pos Real.pi_pos).le)
  dsimp only [f] at hy
  rw [turn_zero hc h, he, inner_neg_left,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sub_zero] at hy
  by_contra hn
  have hz := sq_pos_of_pos (norm_pos_iff.mpr hn)

  linarith only [hy,neg_le_abs (-‖x‖^2 - ‖x‖^2),mul_lt_mul_of_pos_left Real.pi_lt_four hz]

theorem quarter_orthogonal (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (hp : p < 1) (he : turn G Δ i j (π/2) x = -x) :
    x ∈ (Band G Δ p)ᗮ := by
  let R := turn G Δ i j (π/2)
  have hR (u : Space G Δ) : R (R (R (R u))) = u := by
    unfold R
    rw [← turn_add hc h,← turn_add hc h,← turn_add hc h,
      show π/2+π/2+π/2+π/2 = 2*π by ring,turn_period hc h]
  have hv (u : Space G Δ) : ⟪R u,x⟫_ℝ = -⟪u,x⟫_ℝ := by
    have hu := turn_inner hc h (π/2) u x
    rw [he,inner_neg_right] at hu
    exact neg_eq_iff_eq_neg.mp hu
  have hm {u : Space G Δ} (hu : u ∈ Band G Δ p) : R u ∈ Band G Δ p :=
    turn_band hc hb h (π/2) hu
  intro v hv'
  let z := v - R v + R (R v) - R (R (R v))
  have h₀ : z ∈ Band G Δ p :=
    (Band G Δ p).sub_mem ((Band G Δ p).add_mem ((Band G Δ p).sub_mem hv' (hm hv'))
      (hm (hm hv'))) (hm (hm (hm hv')))

  have h₁ : R z = -z := by
    unfold z
    rw [map_sub, map_add,map_sub,hR]
    abel
  have hz := congrArg (fun z => ⟪z,x⟫_ℝ) (low_quarter_zero hc hb h hp h₀ h₁)
  simp only [z,inner_sub_left,inner_add_left,hv,inner_zero_left] at hz
  linarith only [hz]

theorem quarter_decay (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (he : turn G Δ i j (π/2) x = -x)
    (hp : 0 ≤ p) (hp' : p < 1) (ht : UnitRadius t) :
    ‖flow G Δ t x‖ ≤ t^p * ‖x‖ :=
  Multiple.Expansion.orthogonal_decay hc hb hp ht (quarter_orthogonal hc hb h hp' he)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
