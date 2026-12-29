module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Isometry

/-! The spatial component covers all forty-eight elements
of the existing cube representation. The internal component moves
the source labels and contributes a scalar sign to each word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open Stress.Insertion.Radial
open Uniqueness.Rank.Radial
open Recovery.Letter.Restart.Symmetry (matrix point matrix_point)
abbrev Axis := Signed (Fin 3)

def cube : Axis →* Cube.Element where
  toFun u := Cube.data.symm ((u⁻¹).perm,fun i => !(u⁻¹).flip i)
  map_one' := by rw [inv_one]; rfl
  map_mul' u v := by
    rw [mul_inv_rev]
    apply Cube.data.injective
    rw [Cube.data.apply_symm_apply]
    change _ = Fixed.Gap.Tower.Motion.product
      ((u⁻¹).perm,fun i => !(u⁻¹).flip i) ((v⁻¹).perm,fun i => !(v⁻¹).flip i)
    refine Prod.ext rfl (funext fun i => ?_)
    change (!( (u⁻¹).flip i ^^ (v⁻¹).flip ((u⁻¹).perm i))) =
      if !(u⁻¹).flip i then !(v⁻¹).flip ((u⁻¹).perm i) else !(!(v⁻¹).flip ((u⁻¹).perm i))
    cases (u⁻¹).flip i <;> cases (v⁻¹).flip ((u⁻¹).perm i) <;> rfl

theorem matrix_cube (u : Axis) : Cube.matrix (cube u) = matrix u := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [matrix_point]
  funext i
  rw [Cube.matrix_apply]
  have he : Cube.data (cube u) = ((u⁻¹).perm,fun j => !(u⁻¹).flip j) :=
    Cube.data.apply_symm_apply _
  rw [he]
  change (direction (!(u⁻¹).flip i) : ℝ) * x ((u⁻¹).perm i) = (u⁻¹).pull Neg.neg x i
  cases h : (u⁻¹).flip i <;> simp [Signed.pull,Signed.twist,h,direction]

theorem cube_surjective : Function.Surjective cube := by
  intro g
  let u : Axis := ⟨(Cube.data g).1,fun i => !(Cube.data g).2 i⟩
  refine ⟨u⁻¹,Cube.data.injective ?_⟩
  change Cube.data (Cube.data.symm (((u⁻¹)⁻¹).perm,fun i => !((u⁻¹)⁻¹).flip i)) = _
  rw [Cube.data.apply_symm_apply,inv_inv]
  exact Prod.ext rfl (funext fun i => Bool.not_not ((Cube.data g).2 i))

def recolor (v : Internal) (a : Word) : Word := {a with label := v.perm ∘ a.label}

def moved (g : Group3) (a : Word) := Cube.word (cube g.1) (recolor g.2 a)

theorem moved_label (g : Group3) (a : Word) :
    (moved g a).label = g.2.perm ∘ a.label := rfl

theorem moved_point (g : Group3) (a : Word) :
    (moved g a).point = point g.1 ∘ a.point :=
  funext fun i => by
    change (Cube.matrix (cube g.1)).mulVec (a.point i) = point g.1 (a.point i)
    rw [matrix_cube,matrix_point]

theorem moved_one (a : Word) : moved 1 a = a := by
  rw [moved,Prod.fst_one,map_one,Cube.word_one]
  rfl

theorem moved_mul (g h : Group3) (a : Word) : moved (g*h) a = moved g (moved h a) := by
  rw [moved,Prod.fst_mul,map_mul,Cube.word_mul]
  rfl

theorem moved_shrink (g : Group3) {t : ℝ} (ht : UnitRadius t) (a : Word) :
    moved g (ht.word a) = ht.word (moved g a) := Cube.word_shrink _ ht (recolor g.2 a)

theorem factor_one {n : ℕ} (l : Fin n → Fin 2) : factor 1 l = 1 := by
  exact Finset.prod_eq_one (fun _ _ => rfl)

theorem factor_mul {n : ℕ} (s t : Internal) (l : Fin n → Fin 2) :
    factor (s*t) l = factor t l * factor s (t.perm ∘ l) := by
  unfold factor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (if t.flip (l i) ^^ s.flip (t.perm (l i)) then (-1:ℝ) else 1) = _
  cases ht : t.flip (l i) <;> cases hs : s.flip (t.perm (l i)) <;>
    simp [Signed.sign,ht,hs]

theorem factor_append {n m : ℕ} (g : Internal) (i : Fin n → Fin 2) (j : Fin m → Fin 2) :
    factor g (Fin.append i j) = factor g i * factor g j := by
  simp only [factor,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
