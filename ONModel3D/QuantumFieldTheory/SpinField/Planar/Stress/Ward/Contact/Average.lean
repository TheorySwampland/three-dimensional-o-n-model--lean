module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Orbit

/-! A rotation about any stress center preserves the product Lebesgue
measure of all the spectator positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

def mirrorAxis (k i : Fin 3) : ℝ ≃ᵐ ℝ :=
  if i = (axes k).2 then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

def cubeTurn (k : Fin 3) : Point 2 ≃ᵐ Point 2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (swapAxis k)).trans
    (MeasurableEquiv.piCongrRight (mirrorAxis k))

theorem cubeTurn_apply (k : Fin 3) (z : Point 2) : cubeTurn k z = quarter k z := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (swapAxis k)
  have he (i : Fin 3) : E z (swapAxis k i) = z i :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 => ℝ) _ z i
  funext i
  change mirrorAxis k i (E z i) = _
  have h := mode_swap k
  by_cases hi : i = (axes k).1
  · subst i
    have hu := he (axes k).2
    rw [swapAxis, Equiv.swap_apply_right] at hu
    simp [mirrorAxis, h, hu, quarter, plane_left h]
  by_cases hj : i = (axes k).2
  · subst i
    have hu := he (axes k).1
    rw [swapAxis, Equiv.swap_apply_left] at hu
    simp [mirrorAxis, hu, quarter, plane_right h]
  have hu := he i
  rw [swapAxis, Equiv.swap_apply_of_ne_of_ne hi hj] at hu
  simp [mirrorAxis, hj, hu, quarter, plane_other hi hj]

theorem cubeTurn_preserving (k : Fin 3) : MeasurePreserving (cubeTurn k) := by
  have hm (i : Fin 3) : MeasurePreserving (mirrorAxis k i) := by
    unfold mirrorAxis
    split
    · exact Measure.measurePreserving_neg _
    exact MeasurePreserving.id _
  have he : MeasurePreserving (MeasurableEquiv.piCongrRight (mirrorAxis k)) :=
    volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
      (f := fun i => ⇑(mirrorAxis k i)) hm
  exact he.comp (volume_measurePreserving_piCongrLeft _ _)

def around (x : Point 2) (k : Fin 3) : Point 2 ≃ᵐ Point 2 :=
  ((MeasurableEquiv.addRight (-x)).trans (cubeTurn k)).trans (MeasurableEquiv.addRight x)

theorem around_apply (x : Point 2) (k : Fin 3) (y : Point 2) :
    around x k y = quarter k (y - x) + x := by
  change cubeTurn k (y + -x) + x = _
  rw [cubeTurn_apply, sub_eq_add_neg]

theorem around_scaled (x : Point 2) (k : Fin 3) (ρ : ℝ) (z : Point 2) :
    around x k (ρ • z + x) = ρ • quarter k z + x := by
  rw [around_apply, add_sub_cancel_right, quarter, ← plane_mulVec, ← plane_mulVec,
    Matrix.mulVec_smul]

theorem around_preserving (x : Point 2) (k : Fin 3) :
    MeasurePreserving (around x k) :=
  (measurePreserving_add_right volume x).comp
    ((cubeTurn_preserving k).comp (measurePreserving_add_right volume (-x)))

variable {n : ℕ}

def move (x : Point 2) (k : Fin 3) (i : Fin n) :
    Config 2 n ≃ᵐ Config 2 n :=
  MeasurableEquiv.piCongrRight (fun j => if j = i then around x k else .refl _)

theorem move_preserving (x : Point 2) (k : Fin 3) (i : Fin n) :
    MeasurePreserving (move x k i) := by
  refine volume_preserving_pi (α' := fun _ : Fin n => Point 2)
    (β' := fun _ : Fin n => Point 2)
    (f := fun j => ⇑(if j = i then around x k else .refl _)) ?_
  intro j
  split
  · exact around_preserving _ _
  exact MeasurePreserving.id _

theorem move_apply (x : Point 2) (k : Fin 3) (i : Fin n) (y : Config 2 n) (j : Fin n) :
    move x k i y j = if j = i then around x k (y j) else y j := by
  change (if j = i then around x k else .refl _) (y j) = _
  split <;> rfl

theorem move_cons (x : Point 2) (k : Fin 3) (w : Point 2) (y : Config 2 n) :
    move x k 0 (Fin.cons w y) = Fin.cons (around x k w) y := by
  funext i
  cases i using Fin.cases <;> simp [move_apply]

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
