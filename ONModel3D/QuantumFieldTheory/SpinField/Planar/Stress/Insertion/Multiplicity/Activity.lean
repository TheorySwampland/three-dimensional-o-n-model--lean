module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Annulus

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! One rotation matrix element suffices to detect an entire residual
spin-two tensor. In particular no choice of a polarization basis or of
a normalization of the second copy is needed. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

theorem angular_entry (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (hij : i < j) (a b : Fin 3) :
    angularVelocity G Δ i j (T a b).val = -Single.action (values T) a b i j := by
  have h := congrArg Subtype.val (covariant_J hc hb hT hij a b)
  rw [values_action] at h
  exact neg_eq_iff_eq_neg.mp h

theorem angular_shear (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) :
    angularVelocity G Δ 0 1 (T 0 0).val = (-2:ℝ) • (T 0 1).val := by
  rw [angular_entry hc hb hT (by decide : (0:Fin 3) < 1)]
  simp [Single.action,values,hT.symmetric 1 0]
  module

theorem tensor_zero_of_shear (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T)
    (he : ⟪(T 0 1).val,angularVelocity G Δ 0 1 (T 0 0).val⟫_ℝ = 0) :
    ∀ i j, T i j = 0 := by
  rw [angular_shear hc hb hT,real_inner_smul_right] at he
  have hh : ⟪T 0 1,T 0 1⟫_ℝ = 0 :=
    (mul_eq_zero.mp he).resolve_left (by norm_num)
  exact fun i j => (inner_self_eq_zero (𝕜 := ℝ)).mp
    (orthogonal_of_shear hT hT hh i j i j)

theorem tensor_zero_of_annular (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T)
    {α : Type*} {p : Filter α} [p.NeBot] {A D : α → Collision.Coefficient}
    (ha : Collision.Annular p A D)
    (he : Tendsto (fun t => Collision.rotation (A t) (Collision.turn 0 1) 0 0) p
      (𝓝 ⟪(T 0 1).val,angularVelocity G Δ 0 1 (T 0 0).val⟫_ℝ)) :
    ∀ i j, T i j = 0 :=
  tensor_zero_of_shear hc hb hT
    (tendsto_nhds_unique he (ha.active (Collision.turn_skew 0 1) 0 0))

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
