module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free
import Mathlib.Algebra.BigOperators.Fin

/-! Each leg keeps its own unit. Finite linear combinations of multisets support propagation and multiplication by previously opened exterior words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)
open QFTInfra.Foundation (Point)

variable (J : Type) [CommRing J]

abbrev Leg := Point 2 × Spacing × Fin 2
abbrev Space (J : Type) [CommRing J] := Speed.Depth.Radial.Magnetic.Word.Cut.Free.Space J Leg

abbrev token (x : Leg) : Space J := Speed.Depth.Radial.Magnetic.Word.Cut.Free.token J x

def word (w : Family) : Space J := ∏ i, token J (w.2 i).pin

theorem word_join (v w : Family) : word J (join v w) = word J v * word J w := by
  unfold word join
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

def phi (i : Fin 2) : Space J := word J (leaf (Frame.unit,i))

def resizeLeg (b : Spacing) (t : Leg) : Leg := (b.val • t.1,b*t.2.1,t.2.2)

def resizeWord (b : Spacing) : Multiset Leg →+ Multiset Leg where
  toFun := Multiset.map (resizeLeg b)
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

def move (b : Spacing) : Space J →ₐ[J] Space J :=
  AddMonoidAlgebra.mapDomainAlgHom J J (resizeWord b)

theorem move_token (b : Spacing) (t : Leg) :
    move J b (token J t) = token J (resizeLeg b t) := by
  change AddMonoidAlgebra.mapDomain (resizeWord b) (AddMonoidAlgebra.single {t} 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (({t} : Multiset Leg).map (resizeLeg b)) 1 = _
  rw [Multiset.map_singleton]
  rfl

theorem move_word (b : Spacing) (w : Family) :
    move J b (word J w) = word J (shrinkBy b w) := by
  rw [word,map_prod]
  unfold word shrinkBy
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [move_token]
  change token J (resizeLeg b (w.2 i).pin) = token J ((w.2 i).scale b).pin
  cases w.2 i <;> rfl

def radial (B : Spacing) : Module.End J (Space J) := (move J (lens B 1)).toLinearMap

theorem radial_word (B : Spacing) (w : Family) (n : ℕ) :
    (radial J B^n) (word J w) = word J (shrinkBy (lens B n) w) := by
  induction n with
  | zero =>
    have he : shrinkBy (lens B 0) w = w := by
      rw [Short.lens_zero]
      exact Sigma.ext rfl (heq_of_eq (funext fun i => scale_one one_pos (w.2 i)))
    rw [he,pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ']
    change move J (lens B 1) ((radial J B^n) (word J w)) = _
    have he : lens B 1 * lens B n = lens B (n+1) := by
      apply Subtype.ext
      rw [spacing_mul,lens_val,lens_val,lens_val,pow_one,pow_succ']
    rw [ih,move_word,scale_scale,he]

variable {J}

def moment (L : Space J →ₗ[J] J) (w : Family) := L (word J w)

def view (L : Space J →ₗ[J] J) (O : Family) : Space J →ₗ[J] J :=
  L.comp (LinearMap.mul J _ (word J O))

theorem view_word (L : Space J →ₗ[J] J) (O I : Family) :
    view L O (word J I) = moment L (join O I) := by
  rw [moment,word_join]
  rfl

theorem view_radial (L : Space J →ₗ[J] J) (B : Spacing) (O I : Family) (n : ℕ) :
    view L O ((radial J B^n) (word J I)) = moment L (join O (shrinkBy (lens B n) I)) := by
  rw [radial_word,view_word]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
