module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal

/-! The same spectral cutoff is taken in all tensor entries. This
retains the full spatial transformation law and its angular generators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Fixed Stress.Insertion.Radial
open Stress.Visible.Spin (Family action Covariant)
open Thermal.Infrared.Energy (cut cut_frame)
open Matrix

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p d : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

theorem permute (π : Equiv.Perm (Fin 3)) :
    ∃ B : Tensor, B.transpose * B = 1 ∧
      ∀ (v : Family (Space G Δ)) i j, rotate B v i j = v (π i) (π j) := by
  let B := cubeMatrix π (fun _ => true)
  refine ⟨B.transpose,?_,?_⟩
  · rw [transpose_transpose]
    exact mul_eq_one_comm.mp (Fixed.Construction.Mesh.Chain.cube_ortho π _)
  intro v i j
  simp [rotate,B,cubeMatrix,direction,ite_smul]

theorem place_pair {i j : Fin 3} (h : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  let e := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hn : i ≠ e 1 := he ▸ e.injective.ne (by decide : (0:Fin 3) ≠ 1)
  exact ⟨e.trans (Equiv.swap (e 1) j),by simp [he,Equiv.swap_apply_of_ne_of_ne hn h],
    Equiv.swap_apply_left _ _⟩

theorem rotate_cut (v : Family (Space G Δ)) {B : Tensor} (hB : B.transpose * B = 1)
    (h : ∀ i j, spatial G Δ B (v i j) = rotate B v i j) (i j : Fin 3) :
    spatial G Δ B (cut hc hb p (v i j)) =
      rotate B (fun a b => cut hc hb p (v a b)) i j := by
  rw [← cut_frame hc hb p hB,h]
  simp only [rotate,map_sum,map_smul]

theorem covariant (v : Family (Primary G Δ d))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j).val = rotate B (fun a b => (v a b).val) i j) :
    Covariant (angles hc hb d) v := by
  have he {a b : Fin 3} (hab : a ≠ b) (i j : Fin 3) :
      J hc hb d hab (v i j) = action v a b i j := by
    refine (motion_velocity hc hb hab (v i j)).unique
      ((rotate_deriv v a b i j).congr_of_eventuallyEq (.of_forall fun t => ?_))
    apply Subtype.ext
    change turn G Δ a b (-t) (v i j).val = _
    rw [turn,hr _ (plane_orthogonal hab _)]
    simp only [rotate,Submodule.coe_sum,Submodule.coe_smul]
  exact ⟨hs,ht,he (by decide),he (by decide),he (by decide)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
