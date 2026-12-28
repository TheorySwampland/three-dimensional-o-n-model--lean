module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A closed energy interval can be read from backward radial orbits:
the inverse dilations cost at most a given power. The compatibility
identity makes the estimate sharp, independently of the original growth
constant. This formulation needs no prior spectral discreteness. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

variable {p : ℝ} {x : Space G Δ} {u : ℝ → Space G Δ}

structure Backward (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ)
    (u : ℝ → Space G Δ) : Prop where
  agrees : ∀ s t : ℝ, UnitRadius s → UnitRadius t → flow G Δ s (u (s*t)) = u t
  bound : ∃ C : ℝ, ∀ t : ℝ, UnitRadius t → ‖u t‖ ≤ C * t^(-p)

def Band (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) : Submodule ℝ (Space G Δ) where
  carrier := {v | ∃ u, Backward G Δ p u ∧ u 1 = v}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨fun _ _ _ _ => map_zero _, 0, ?_⟩, rfl⟩
    simp
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v,hv,rfl⟩
    obtain ⟨C,hC⟩ := hu.bound
    obtain ⟨D,hD⟩ := hv.bound
    refine ⟨fun t => u t + v t, ⟨?_, C+D, ?_⟩,rfl⟩
    · intro s t hs ht
      rw [map_add,hu.agrees s t hs ht,hv.agrees s t hs ht]
    intro t ht
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))

  smul_mem' := by
    rintro a _ ⟨u,hu,rfl⟩
    obtain ⟨C,hC⟩ := hu.bound
    refine ⟨fun t => a • u t, ⟨?_, ‖a‖*C, ?_⟩,rfl⟩
    · intro s t hs ht
      rw [map_smul,hu.agrees s t hs ht]
    intro t ht
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

theorem Backward.restore (h : Backward G Δ p u) (ht : UnitRadius t) :
    flow G Δ t (u t) = u 1 := by
  simpa only [mul_one] using h.agrees t 1 ht unit_one

theorem Backward.sharp (h : Backward G Δ p u) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (ht : UnitRadius t) : ‖u t‖ ≤ ‖u 1‖ * t^(-p) := by
  have he (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : ‖u r‖^2 = ⟪u 1,u (r*r)⟫_ℝ := by
    have hs : UnitRadius r := ⟨hr,hr'⟩
    rw [← h.restore hs, flow_symm hc hb hs, h.agrees r r hs hs,
      real_inner_self_eq_norm_sq]
  have hpow (r : ℝ) (hr : 0 < r) : r^(-p + -p) = (r^(-p))^2 := by
    rw [Real.rpow_add hr,sq]
  obtain ⟨C,hC⟩ := h.bound
  have hB (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      ‖u r‖^2 ≤ C^2 * r^(-p + -p) := by
    rw [hpow r hr,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC r ⟨hr,hr'⟩) _
  have hh := growth u _ ⟨_,hB⟩ he ht.1 ht.2
  rw [hpow t ht.1, ← mul_pow] at hh
  exact le_of_sq_le_sq hh (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht.1.le _))

theorem Backward.shift (h : Backward G Δ p u) (ht : UnitRadius t) :
    Backward G Δ p (fun r => u (r*t)) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨?_,C * t^(-p),?_⟩
  · intro a b ha hb
    rw [mul_assoc]
    exact h.agrees _ _ ha (hb.mul ht)
  intro r hr
  exact (hC _ (hr.mul ht)).trans_eq (by rw [Real.mul_rpow hr.1.le ht.1.le];ring)

theorem band_restore (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (ht : UnitRadius t) :
    ∃ w ∈ Band G Δ p, flow G Δ t w = x ∧ ‖w‖ ≤ ‖x‖ * t^(-p) := by
  obtain ⟨u,h,rfl⟩ := hx
  exact ⟨u t, ⟨_,h.shift ht,congrArg u (one_mul _)⟩, h.restore ht, h.sharp hc hb ht⟩

theorem band_estimate (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (ht : UnitRadius t) (f : Space G Δ) :
    |⟪x,f⟫_ℝ| ≤ ‖x‖ * t^(-p) * ‖flow G Δ t f‖ := by
  obtain ⟨w,_,hw,hb'⟩ := band_restore hc hb hx ht
  have he : ⟪x,f⟫_ℝ = ⟪w,flow G Δ t f⟫_ℝ := by rw [← hw,flow_symm hc hb ht]
  rw [he]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))

theorem band_invariant (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (p : ℝ) :
    ∀ x ∈ Band G Δ p, flow G Δ t x ∈ Band G Δ p := by
  rintro _ ⟨u,h,rfl⟩
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨fun r => flow G Δ t (u r), ⟨?_, C, ?_⟩,rfl⟩
  · intro a b ha hb'
    rw [flow_mul hc hb ha ht,mul_comm a t,← flow_mul hc hb ht ha,h.agrees _ _ ha hb']
  exact fun r hr => (flow_contract hc hb ht _).trans (hC r hr)

theorem band_mono {q : ℝ} (hpq : p ≤ q) : Band G Δ p ≤ Band G Δ q := by
  rintro _ ⟨u,h,rfl⟩
  obtain ⟨C,hC⟩ := h.bound
  have hp : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 unit_one)
  refine ⟨u, ⟨h.agrees,C,fun r hr => ?_⟩,rfl⟩
  exact (hC r hr).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_le_neg hpq)) hp)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
