module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Move


/-! Altering the unit of the distinguished magnetic leg leaves its center and color unchanged. Placing the joint word restores the old exterior exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

open Flow.Slot (scale)
open QFTInfra.Foundation (Point)
open Network.Flow.Mark (Interior)
open Magnetic.Insertion (colorAt)
open Letter.Period.Magnetic.Short (locations)

def attach (O : Family) (i : Fin 2) (d : Spacing) : Family :=
  join O (leaf ((0,d),i))

def leg (F : Network.Flow.Frame κ) (k : ℕ) (i : Fin 2) := leaf ((0,scale F k * F.ends.unit),i)

variable (O : Family) (i : Fin 2) (d e : Spacing)

theorem same_locations :
    locations (attach O i d) = locations (attach O i e) := by
  simp only [attach,Short.Free.join_location]
  rfl

theorem same_color :
    colorAt (attach O i d) = colorAt (attach O i e) := by
  change (fun l : Fin (O.1+1) => colorAt (attach O i d) l) = fun l => colorAt (attach O i e) l
  funext l
  change (Fin.append O.2 (fun _ : Fin 1 => (Sum.inl (0,d,i) : Item)) l).pin.2.2 =
    (Fin.append O.2 (fun _ : Fin 1 => (Sum.inl (0,e,i) : Item)) l).pin.2.2
  cases l using Fin.addCases <;> simp
  rfl

theorem same_units {C : Type} [CommMonoid C] (χ : ℝ → C) :
    Short.units χ (attach O i d) = Short.units χ O * χ d.val := by
  change (∏ j : Fin (O.1+1), χ (Fin.append O.2
    (fun _ : Fin 1 => (Sum.inl (0,d,i) : Item)) j).first) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  change _ * (∏ _ : Fin 1, χ d.val) = _
  rw [Fin.prod_univ_one]
  rfl

theorem interior (ho : Interior (attach O i d)) : Interior (attach O i e) := by
  have hi : Function.Injective (locations (attach O i d)) := ho.2
  rw [same_locations O i d e] at hi
  refine ⟨?_,hi⟩
  have hp : Plain O := by
    intro j
    have hx := ho.1 (Fin.castAdd 1 j)
    simpa only [attach,Flow.join,leaf,Fin.append_left] using hx
  exact hp.join (fun _ => rfl)

theorem place_join (c : Point 2) (a : Spacing) (w t : Family) :
    place c a (join w t) = join (place c a w) (place c a t) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change act (c,a) (Fin.append w.2 t.2 i) =
    Fin.append (act (c,a) ∘ w.2) (act (c,a) ∘ t.2) i
  cases i using Fin.addCases <;> simp

theorem place_leg (a : Spacing) :
    place 0 a (leaf ((0,d),i)) = leaf ((0,a*d),i) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
  change (Sum.inl (a.val • (0 : Point 2) + 0,a*d,i) : Item) = _
  rw [smul_zero,add_zero]
  rfl

theorem scale_mul (F : Network.Flow.Frame κ) (k j : ℕ) :
    scale F k * scale F j = scale F (k+j) := by
  apply Subtype.ext
  change (scale F k).val * (scale F j).val = _
  rw [Flow.Slot.scale_val,Flow.Slot.scale_val,Flow.Slot.scale_val,pow_add,mul_inv]

theorem place_leg_join (F : Network.Flow.Frame κ) (k j : ℕ) :
    place 0 (scale F k) (join O (leg F j i)) =
      join (place 0 (scale F k) O) (leg F (k+j) i) := by
  have he : scale F k * (scale F j * F.ends.unit) = scale F (k+j) * F.ends.unit := by
    rw [← scale_mul]
    exact Subtype.ext (mul_assoc _ _ _).symm
  rw [place_join,leg,leg,place_leg,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
