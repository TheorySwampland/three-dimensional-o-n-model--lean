module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Gap

/-! The low projection of the tensor itself is conserved. This avoids
a separate choice of one primary tensor for each lattice polarization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open QFTInfra.CFT Stress Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial.Mirror (Gain Internal SpatialEven)
open Thermal.Infrared.Energy (cut cut_mem)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q t r : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ 3)) (hg : Gain (spin G) Δ q) (hq : 2 < q)
    (v : Family (Space G Δ))
    (hs : ∀ i j, v i j = v j i) (ht : ∑ i, v i i = 0)
    (hr : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
      spatial G Δ B (v i j) = rotate B v i j)
    (hi : ∀ i j, Internal (v i j))

include hf hg hq hs ht hr hi in
theorem low_zero (ha : Stress.Insertion.Radial.Regular r) (hu : UnitRadius t) (j : Fin 3) :
    (∑ i, raised G Δ ha.radius i (flow G Δ t (cut hc hb 3 (v i j)))) = 0 := by
  let y : Family (Space G Δ) := fun i j => cut hc hb 3 (v i j)
  have hm (i j) : y i j ∈ Band G Δ 3 := cut_mem hc hb _ _
  have hl (i j) : Lowest (y i j) := by
    refine hg.lowest hc hb (hm i j) (by linarith) (cut_internal hc hb 3 (hi i j)) ?_
    exact cut_even hc hb 3 ((hr (-1) (by simp) i j).trans (rotate_neg v i j))
  have hsym (i j) : y i j = y j i := congrArg (cut hc hb 3) (hs i j)
  have htr : ∑ i, y i i = 0 := by
    unfold y
    rw [← map_sum,ht,map_zero]
  have ho (B : Tensor) (hB : B.transpose * B = 1) (i j : Fin 3) :
      spatial G Δ B (y i j) = rotate B y i j := rotate_cut hc hb v hB (hr B hB) i j
  have hp := threshold hc hb hf y hsym htr ho hm hl
  let z : Family (Primary G Δ 3) := fun i j => ⟨y i j,hp i j⟩
  have h₀ := covariant hc hb z (fun i j => Subtype.ext (hsym i j))
    (by apply Subtype.ext; simpa only [Submodule.coe_sum,Submodule.coe_zero] using htr) ho
  have hz : (∑ i, raised G Δ ha.radius i (y i j)) = 0 := by
    rw [Fin.sum_univ_three]
    exact displacement_zero hc hb h₀ ha j
  have hd (i) : flow G Δ t (y i j) = t^(3:ℝ) • y i j := (hp i j).1 t hu
  change (∑ i, raised G Δ ha.radius i (flow G Δ t (y i j))) = 0
  simp only [hd,map_smul,← Finset.smul_sum,hz,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
