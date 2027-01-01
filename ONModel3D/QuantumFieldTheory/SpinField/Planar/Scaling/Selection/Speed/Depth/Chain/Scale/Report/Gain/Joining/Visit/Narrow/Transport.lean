module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Branch

/-! Transfer uniform slot estimates by testing predicates of the current
scale and the selected slot. The target need not have a total map to
the source outside the eventual set of admissible words. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open Asymptotics Filter Real PowerSeries WordJet

variable {ι σ τ : Type*} {l : Filter ι} {g : Filter σ} {f : Filter τ}
    {a : ι → ℝ} {b : σ → ℝ} {d : τ → ℝ}
    {U : ι → Slot} {V : σ → Slot} {W : τ → Slot} {H c : ℝ} {D : ℕ}

theorem Growth.transport (h : Growth l a U)
    (he : ∀ P : ℝ → Slot → Prop, (∀ᶠ i in l, P (a i) (U i)) → ∀ᶠ s in g, P (b s) (V s)) :
    Growth g b V := by
  refine ⟨he (fun _ u => |coeff 0 u.series| ≤ u.cost / 2) h.zero,?_⟩
  intro j
  apply IsLittleO.of_bound
  intro ε hε
  exact he (fun x u => ‖|coeff (j+1) u.series| * |(√x)⁻¹| ^ (j+1)‖ ≤ ε * ‖u.cost‖)
    ((h.positive j).bound hε)

theorem Transfer.join_by (h : Transfer l a U H c D) (h' : Transfer g b V H c D)
    (he : ∀ P : ℝ → Slot → Prop, (∀ᶠ i in l, P (a i) (U i)) →
      (∀ᶠ s in g, P (b s) (V s)) → ∀ᶠ t in f, P (d t) (W t)) :
    Transfer f d W H c D := by
  refine ⟨⟨fun m => he (fun x u => radius realNorm m (√x)⁻¹ u.series ≤ u.cost)
    (h.control.bounded m) (h'.control.bounded m),?_⟩,?_⟩
  · intro R
    filter_upwards [h.control.accuracy R,h'.control.accuracy R] with m hm hm'
    exact he (fun x u => |u.prediction - WordJet.read m u.series| ≤ x^R) hm hm'
  exact he (fun x u => |u.prediction| ≤ u.cost ∧ |u.actual-u.prediction| ≤
    exp (H * (1-log x) - c * ⌈(D:ℝ) * (1-log x)⌉₊)) h.stationary h'.stationary

theorem Transfer.transport (h : Transfer l a U H c D)
    (he : ∀ P : ℝ → Slot → Prop, (∀ᶠ i in l, P (a i) (U i)) → ∀ᶠ s in g, P (b s) (V s)) :
    Transfer g b V H c D :=
  h.join_by h fun P hP _ => he P hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
