module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Threshold

/-! Isolate one vector in a radial energy band. The other allowed
states are orthogonal to the entire band, including its endpoint.
The normalized radial maps preserve this closed subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p s t : ℝ}
    {v x : Space G Δ}

def sector (p : ℝ) (v : Space G Δ) : Submodule ℝ (Space G Δ) where
  carrier := {x | x - ⟪x,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x + y - ⟪x+y,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ
    rw [inner_add_left,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro r x hx
    change r • x - ⟪r • x,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ
    rw [real_inner_smul_left,mul_smul,← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem sector_closed : IsClosed (sector p v : Set (Space G Δ)) :=
  (Submodule.isClosed_orthogonal (Band G Δ p)).preimage
    (show Continuous (fun x => x - ⟪x,v⟫_ℝ • v) by fun_prop)

instance sector_complete : CompleteSpace (sector p v) := sector_closed.completeSpace_coe

theorem sector_self (hv : ⟪v,v⟫_ℝ = 1) : v ∈ sector p v := by
  change v - ⟪v,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ
  rw [hv,one_smul,sub_self]
  exact Submodule.zero_mem _

def normalized (G : ScalarStressKernel 2 (Fin 2)) (Δ p t : ℝ) :
    Space G Δ →L[ℝ] Space G Δ := (t^p)⁻¹ • flow G Δ t

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (he : Eigen G Δ p v)
include hc hb

theorem norm_symm (ht : UnitRadius t) (x y : Space G Δ) :
    ⟪normalized G Δ p t x,y⟫_ℝ = ⟪x,normalized G Δ p t y⟫_ℝ := by
  rw [normalized,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,
    flow_symm hc hb ht]

theorem norm_mul (ht : UnitRadius t) (hs : UnitRadius s) (x : Space G Δ) :
    normalized G Δ p t (normalized G Δ p s x) = normalized G Δ p (t*s) x := by
  simp only [normalized,smul_apply,map_smul,flow_mul hc hb ht hs,smul_smul,
    Real.mul_rpow ht.1.le hs.1.le,mul_inv]
  rw [mul_comm ((s^p)⁻¹)]

include he

theorem coordinate (ht : UnitRadius t) (x : Space G Δ) :
    ⟪normalized G Δ p t x,v⟫_ℝ = ⟪x,v⟫_ℝ := by
  rw [norm_symm hc hb ht,normalized,smul_apply,he t ht,
    inv_smul_smul₀ (Real.rpow_pos_of_pos ht.1 p).ne']

theorem residual (ht : UnitRadius t) (x : Space G Δ) :
    normalized G Δ p t x - ⟪normalized G Δ p t x,v⟫_ℝ • v =
      normalized G Δ p t (x - ⟪x,v⟫_ℝ • v) := by
  rw [coordinate hc hb he ht,map_sub,map_smul,normalized,smul_apply,smul_apply,he t ht,
    inv_smul_smul₀ (Real.rpow_pos_of_pos ht.1 p).ne']

theorem invariant (ht : UnitRadius t) (hx : x ∈ sector p v) :
    normalized G Δ p t x ∈ sector p v := by
  change normalized G Δ p t x - ⟪normalized G Δ p t x,v⟫_ℝ • v ∈ (Band G Δ p)ᗮ
  rw [residual hc hb he ht]
  intro y hy
  rw [← norm_symm hc hb ht]
  exact hx _ (Submodule.smul_mem _ _ (band_invariant hc hb ht p y hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
