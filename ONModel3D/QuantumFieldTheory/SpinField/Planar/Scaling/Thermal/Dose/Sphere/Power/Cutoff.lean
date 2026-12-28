module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power.Return

/-! Below the leading power the entire band is orthogonal
to the state. This statement is unchanged on replacing the
state by any positive radial heat step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power

open Critical QFTInfra.Foundation QFTInfra.CFT Filter Stress
open Stress.Insertion.Radial
open Stress.Multiple.Expansion
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d p q t : ℝ} {x : Space G Δ}

variable {y : Space G Δ} (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem Leading.below (hl : Leading G Δ x d y) (hp : p < d) : x ∈ (Band G Δ p)ᗮ := by
  intro z hz
  have he := (Real.continuousAt_rpow_const 0 (d-p)
    (.inr (sub_nonneg.mpr hp.le))).tendsto
  rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at he
  have ht := ((he.mono_left nhdsWithin_le_nhds).mul hl.limit.norm).const_mul ‖z‖
  rw [zero_mul,mul_zero] at ht
  refine abs_nonpos_iff.mp (ge_of_tendsto ht ?_)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  refine (band_estimate hc hb hz ⟨ht.1,ht.2.le⟩ x).trans_eq ?_
  have hp' := Real.rpow_pos_of_pos ht.1 d
  rw [norm_smul_of_nonneg (inv_pos.mpr hp').le,Real.rpow_sub ht.1, Real.rpow_neg ht.1.le]
  field_simp

theorem orthogonal_iff (ht : UnitRadius t) :
    flow G Δ t x ∈ (Band G Δ p)ᗮ ↔ x ∈ (Band G Δ p)ᗮ := by
  constructor
  · intro h z hz
    obtain ⟨w,hw,rfl,_⟩ := band_restore hc hb hz ht
    rw [flow_symm hc hb ht]
    exact h _ hw
  intro h z hz
  rw [← flow_symm hc hb ht]
  exact h _ (band_invariant hc hb ht p z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Power
end
