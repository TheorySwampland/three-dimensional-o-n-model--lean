module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering

/-! Pair a weak lowering with any vector at a regular positive
radius. A lowered state of energy zero vanishes, even without a
separate multiplicity assumption on that energy. -/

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

variable {G : ScalarStressKernel 2 (Fin 2)} {x y : Space G Δ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb

theorem dual (h : Lowers i x y) (ht : Regular t) (b : Space G Δ) :
    ⟪y,flow G Δ t b⟫ = ⟪x,raised G Δ ht.radius i b⟫ := by
  refine (dense_lift G Δ).induction_on
    (p := fun b => ⟪y,flow G Δ t b⟫ = ⟪x,raised G Δ ht.radius i b⟫) b
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  rw [raised_lift hc hb (transverse_bound hc hb) ht,flow_lift hc hb ht.radius,
    ← lift_shrink G Δ ht.radius,h]

theorem lower_zero (h : Lowers i x y) (he : Eigen G Δ 0 y) : y = 0 := by
  obtain ⟨r,hr⟩ := exists_regular
  have h₀ := low_primary hc hb (transverse_bound hc hb) he.band zero_lt_one
  let z : Primary G Δ 0 := ⟨y,he,h₀⟩
  have hz := primary_gram_diag hc hb hr i z
  rw [mul_zero,zero_mul] at hz
  have hv : raised G Δ hr.radius i y = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hu := dual hc hb h hr y
  rw [he _ hr.radius,Real.rpow_zero,one_smul,hv,inner_zero_right] at hu
  exact inner_self_eq_zero.mp hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
