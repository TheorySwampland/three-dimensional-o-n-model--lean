module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Response
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Graph

/-! The homogeneous field on the actual periodic cube.
The constant in the cumulant bound does not depend on its period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

open StatisticalMechanics LeeYang FixedCenter.Large
open FixedCenter.Large.Response (tilt exchange_eq total_eq)
open PhaseDiagram.Threshold (Side Cube project)
open Critical.Activation (total)
open NonGaussian Threshold

theorem torus {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β h : ℝ}
    (p : Site →+ T) (i : Fin N) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    let X : (T → Spin N) → ℝ := total i
    let K := tilt β p i h
    let u := mean K X
    let v := mean K (fun σ => (X σ - u) ^ 2)
    let w := mean K (fun σ => (X σ - u) ^ 4)
    h ^ 2 * v + h ^ 4 * (w - 3 * v ^ 2) / 6 ≤ 2 * h * u := by
  have ha : Admits i (action β p) := by
    have he := ExternalField.Decay.admits_graphAction (a := i) Prod.fst (target p)
      (w := 0) (A := 0) (fun _ => hβ) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ => rfl)
    convert he using 1
    funext σ
    simp [ExternalField.Decay.graphAction,exchange_eq]
  have hd := direction ha (f := fun _ => 1) (fun _ => zero_le_one) hh
  rw [← funext (total_eq (T := T) i)] at hd
  exact hd

theorem periodic (L : Side) {h : ℝ} (hh : 0 < h) :
    let X : (Cube L → Spin 2) → ℝ := total 0
    let K := tilt (N := 2) betaChi (project L) 0 h
    let u := mean K X
    let v := mean K (fun σ => (X σ - u) ^ 2)
    let w := mean K (fun σ => (X σ - u) ^ 4)
    h ^ 2 * v + h ^ 4 * (w - 3 * v ^ 2) / 6 ≤ 2 * h * u :=
  torus (N := 2) (project L) 0 betaChi_pos.le hh.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant
