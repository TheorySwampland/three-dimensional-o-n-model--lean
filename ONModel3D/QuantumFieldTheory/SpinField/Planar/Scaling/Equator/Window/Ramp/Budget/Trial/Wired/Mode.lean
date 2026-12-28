module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! The two aligned roots of a finite graph. Empty sets and loops
are permitted. Interchanging disjoint roots conjugates the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open StatisticalMechanics.PhaseDiagram
open Thermal.Ring (identify)
open Thermal.Ring.Patch (root τ)
open Thermal.Length.Weak.Exterior (edges)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def mode (g : NonGaussian.Bridge.Graph V E) (A B : Finset V) (j : ℕ) :=
  XY.fourier (identify g (root A B)).charge g.coupling
    ((XY.evaluation (none : Option (Option V)) / XY.evaluation (some none)) ^ j)

variable (g : NonGaussian.Bridge.Graph V E) {A B : Finset V}

theorem mode_one (A B : Finset V) : mode g A B 1 = τ g A B := by
  rw [mode,pow_one]
  rfl

theorem mode_le_one (A B : Finset V) (j : ℕ) : mode g A B j ≤ 1 :=
  XY.Current.fourier_le_one _ _ _

private def flipRoot : Option (Option V) → Option (Option V)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

omit [Fintype V] in
private theorem flip_root (h : Disjoint A B) (x : V) :
    root B A x = flipRoot (root A B x) := by
  by_cases hx : x ∈ A
  · simp only [root,ite_eq_right (Finset.disjoint_left.mp h hx),ite_eq_left hx,flipRoot]
  by_cases hy : x ∈ B <;> simp [root,hx,hy,flipRoot]

private theorem flip_le (h : Disjoint A B) (j : ℕ) : mode g A B j ≤ mode g B A j := by
  unfold mode
  rw [← XY.Current.fourier_inv _ _ ((XY.evaluation none / XY.evaluation (some none) :
    XY.Charge (Option (Option V))) ^ j)]
  refine edges (identify g (root A B)) (identify g (root B A)) flipRoot
    (Function.Embedding.refl E) (fun _ => flip_root h _) (fun _ => flip_root h _) (fun _ => le_rfl)
    _ _ ?_
  intro θ
  rw [← inv_pow,inv_div]
  simp only [ContinuousMonoidHom.pow_apply]
  rfl

theorem mode_swap (h : Disjoint A B) (j : ℕ) : mode g A B j = mode g B A j :=
  le_antisymm (flip_le g h j) (flip_le g h.symm j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
end
