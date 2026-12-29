module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Even

/-! Evaluate the divergence Gram form at a regular radius.
At energy two its right hand side is zero, while below two
it is nonpositive. Pairing with the original state eliminates
all three lowerings at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ p d t : ℝ} {i j : Fin 3}

open StressTensor.Unitarity (Angular)
open Real

variable {G : ScalarStressKernel 2 (Fin 2)} {x : Space G Δ}

theorem vanish (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (hd : d ≤ 2) (q : Angular.Row (Primary G Δ d))
    (hL : (angles hc hb d).L q = (-2:ℝ) • q) :
    displacement ht.radius q = 0 := by
  have he := displacement_norm hc hb ht q
  rw [hL,Angular.pair_smul_right,← add_mul,← sub_eq_add_neg] at he
  have hq : 0 ≤ Angular.pair q q := by
    rw [Angular.pair_self]
    positivity
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * (t^d)^2 by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hq)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((he.trans_le hn).antisymm (sq_nonneg _)))

theorem lower_sum_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (q : Fin 3 → Primary G Δ d)
    (hl : ∀ i, Lowers i x (q i).val)
    (he : displacement ht.radius (q 0,q 1,q 2) = 0) : Lowest x := by
  have hs : (∑ i, raised G Δ ht.radius i (q i).val) = 0 := by
    rw [Fin.sum_univ_three]
    exact he
  have hv (i : Fin 3) : ⟪x,raised G Δ ht.radius i (q i).val⟫ = t^d * ‖(q i).val‖^2 := by
    rw [← dual hc hb (hl i) ht, (primary_mem.mp (q i).property).1 _ ht.radius,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hu := congrArg (fun y : Space G Δ => ⟪x,y⟫) hs
  simp only [inner_sum,hv,inner_zero_right,← Finset.mul_sum] at hu
  have hz := (mul_eq_zero.mp hu).resolve_left (Real.rpow_pos_of_pos ht.radius.1 _).ne'
  intro i f
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i
    (Finset.mem_univ _)
  rw [← hl i f,norm_eq_zero.mp (sq_eq_zero_iff.mp hi),inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
