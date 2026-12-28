module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Sector

/-! The backward-orbit band contains all spectral components with
scaling exponent below its upper edge. Thus the complementary flow
has a power bound without any discrete-spectrum hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

theorem flow_commute (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hs : UnitRadius s) :
    Commute (flow G Δ t) (flow G Δ s) := by
  apply ContinuousLinearMap.ext
  intro v
  change flow G Δ t (flow G Δ s v) = flow G Δ s (flow G Δ t v)
  rw [flow_mul hc hb ht hs, flow_mul hc hb hs ht, mul_comm t s]

theorem form_decay (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (ht : UnitRadius t) (hx : x ∈ (Band G Δ p)ᗮ) :
    ⟪x, flow G Δ t x⟫ ≤ t ^ p * ‖x‖ ^ 2 := by
  rcases ht.2.eq_or_lt with he | ht'
  · subst t
    simp [flow_one hc hb]
  obtain ⟨V, hV, hi, hl, hu⟩ := cut (flow G Δ t) (flow_symm hc hb ht)
    (flow_contract hc hb ht) (Real.rpow_pos_of_pos ht.1 p)
  have he := into_band hc hb hV
    (fun s hs => hi _ (flow_commute hc hb hs ht)) ht ht' hp hl
  exact hu x (Submodule.orthogonal_le he hx)

theorem orthogonal_decay (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hp : 0 ≤ p) (ht : UnitRadius t) (hx : x ∈ (Band G Δ p)ᗮ) :
    ‖flow G Δ t x‖ ≤ t ^ p * ‖x‖ := by
  apply le_of_sq_le_sq _
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
  rw [← real_inner_self_eq_norm_sq, flow_inner hc hb ht ht, mul_pow, sq (t ^ p),
    ← Real.mul_rpow ht.1.le ht.1.le]
  exact form_decay hc hb hp (ht.mul ht) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
