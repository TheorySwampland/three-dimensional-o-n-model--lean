module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Five.Rectangle
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open scoped Classical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {X : Type*} [MeasurableSpace X]

private theorem ae_fin_cons {n : ℕ} (M : Fin (n + 1) → Measure X)
    [∀ i, IsProbabilityMeasure (M i)] {p : (Fin (n + 1) → X) → Prop}
    (h : ∀ᵐ x ∂Measure.pi M, p x) :
    ∀ᵐ x ∂M 0, ∀ᵐ y ∂Measure.pi (fun i : Fin n => M i.succ), p (Fin.cons x y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have hp := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove M 0)
  have h' := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.tendsto_ae.eventually h)
  have hcons (x : X) (y : Fin n → X) : e.symm (x, y) = Fin.cons x y := by
    exact Fin.insertNth_zero' x y
  simpa only [hcons, Fin.zero_succAbove] using h'

variable {P : Fin 5 → Measure X} [∀ i, IsProbabilityMeasure (P i)]
  {I : Set (Fin 5)} {S T : Set (Fin 5 → X)}

/-- Return the missing corner using the same coordinate-by-coordinate order as the five
conditional redraws. -/
theorem five (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hst : S =ᵐ[Measure.pi P] T)
    (hs : ∃ good : Set (↥(Iᶜ) → X),
      (∀ᵐ b ∂Measure.pi (fun j : ↥(Iᶜ) => P j.val), b ∈ good) ∧
      ∀ b ∈ good, ∀ b' ∈ good,
        (∀ᵐ a ∂Measure.pi (fun j : I => P j.val), combine I a b ∈ S ↔ combine I a b' ∈ S) ∨
        ∀ᵐ a ∂Measure.pi (fun j : I => P j.val), ¬ (combine I a b ∈ S ∧ combine I a b' ∈ S)) :
    ∀ᵐ x ∂P 0, ∀ᵐ x' ∂P 0, ∀ᵐ y ∂P 1, ∀ᵐ y' ∂P 1, ∀ᵐ a ∂P 2, ∀ᵐ a' ∂P 2,
      ∀ᵐ b ∂P 3, ∀ᵐ b' ∂P 3, ∀ᵐ d ∂P 4, ∀ᵐ d' ∂P 4,
        let p := ![x, y, a, b, d]
        let q := ![x', y', a', b', d']
        p ∈ T → splice I p q ∈ T → splice I q p ∈ T → q ∈ T := by
  have h₀ := Measure.ae_ae_of_ae_prod (ae_fin_cons _ (rectangle_pairs hS hT hst hs))
  filter_upwards [h₀] with x hx
  filter_upwards [hx] with x' hx'
  have h₁ := Measure.ae_ae_of_ae_prod (ae_fin_cons _ hx')
  filter_upwards [h₁] with y hy
  filter_upwards [hy] with y' hy'
  have h₂ := Measure.ae_ae_of_ae_prod (ae_fin_cons _ hy')
  filter_upwards [h₂] with a ha
  filter_upwards [ha] with a' ha'
  have h₃ := Measure.ae_ae_of_ae_prod (ae_fin_cons _ ha')
  filter_upwards [h₃] with b hb
  filter_upwards [hb] with b' hb'
  have h₄ := Measure.ae_ae_of_ae_prod (ae_fin_cons _ hb')
  filter_upwards [h₄] with d hd
  filter_upwards [hd] with d' hd'
  obtain ⟨tail, htail⟩ := hd'.exists
  let z : Fin 5 → X × X := Fin.cons (x, x') (Fin.cons (y, y') (Fin.cons (a, a') (Fin.cons (b, b')
    (Fin.cons (d, d') tail))))
  change (fun i => (z i).1) ∈ T → splice I (fun i => (z i).1) (fun i => (z i).2) ∈ T →
    splice I (fun i => (z i).2) (fun i => (z i).1) ∈ T → (fun i => (z i).2) ∈ T at htail
  have hp : (fun i => (z i).1) = ![x, y, a, b, d] := by
    funext i
    fin_cases i <;> rfl
  have hq : (fun i => (z i).2) = ![x', y', a', b', d'] := by
    funext i
    fin_cases i <;> rfl
  rwa [hp, hq] at htail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
