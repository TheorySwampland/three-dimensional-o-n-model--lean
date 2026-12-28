module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

/-! Enlarge either wired endpoint of a finite graph by composing two
identification maps. Unused root variables are permitted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Thermal.Ring Ring.Patch Ring.Lattice.Certificate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem enlarge (g : NonGaussian.Bridge.Graph V E) {A B S T : Finset V}
    (ha : A ⊆ S) (hb : B ⊆ T) (hd : Disjoint S T) :
    τ g A B ≤ τ g S T := by
  let π : Option (Option V) → Option (Option V) := fun x =>
    match x with
    | none => none
    | some none => some none
    | some (some v) => root S T v
  have he : π ∘ root A B = root S T := by
    funext x
    by_cases hx : x ∈ A
    · simp [root, π, hx, ha hx]
    by_cases hy : x ∈ B
    · have hs : x ∉ S := fun h => Finset.disjoint_left.mp hd h (hb hy)
      simp [root, π, hx, hy, hs, hb hy]
    simp [root, π, hx, hy]
  have hh : identify (identify g (root A B)) π = identify g (root S T) := by
    rw [← he]
    rfl
  have h := fourier_identify (identify g (root A B)) π none (some none) 1
  rw [pow_one, hh] at h
  exact h

theorem endpoint (g : NonGaussian.Bridge.Graph V E) {A B : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) :
    response g 1 x y ≤ τ g A B := by
  have h := fourier_identify g (root A B) x y 1
  have hn : y ∉ A := fun h => Finset.disjoint_left.mp hd h hy
  rw [pow_one, pow_one, show root A B x = none by simp [root,hx],
    show root A B y = some none by simp [root, hn, hy]] at h
  rw [response_one]
  exact h

private theorem reverse_le (g : NonGaussian.Bridge.Graph V E) {A B : Finset V}
    (hd : Disjoint A B) : τ g A B ≤ τ g B A := by
  let π : Option (Option V) → Option (Option V)
    | none => some none
    | some none => none
    | some (some v) => some (some v)
  have he : π ∘ root A B = root B A := by
    funext x
    by_cases hx : x ∈ A
    · have hy := Finset.disjoint_left.mp hd hx
      simp [root, π, hx, hy]
    by_cases hy : x ∈ B <;> simp [root, π, hx, hy]
  have hh : identify (identify g (root A B)) π = identify g (root B A) := by
    rw [← he]
    rfl
  have h := fourier_identify (identify g (root A B)) π none (some none) 1
  simp only [pow_one, hh] at h
  refine h.trans_eq ?_
  change XY.fourier (identify g (root B A)).charge g.coupling
    (XY.evaluation (some none) / XY.evaluation none) = _
  rw [← inv_div, XY.Current.fourier_inv]
  rfl

theorem swap (g : NonGaussian.Bridge.Graph V E) {A B : Finset V}
    (hd : Disjoint A B) : τ g A B = τ g B A :=
  le_antisymm (reverse_le g hd) (reverse_le g hd.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
