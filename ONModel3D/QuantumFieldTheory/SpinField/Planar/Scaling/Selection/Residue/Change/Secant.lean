module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Inverse

/-! The secant and the derivative have the same limiting constant
coefficient. Only the first stationary lines and the raw first-order
drift are used here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Meet Residue
open scoped Topology

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter ι} {w : ι → ℝ} {Z : X → V}
  {φ : Family ι X E} {P : V →L[ℝ] E} {A : Family ι X (X →L[ℝ] E)}
  {raw : Family ι X V} {u : Family ι X X} {Y : Family ι E V} {g : Family ι E E}

private theorem operator_limit {B : ι → X →L[ℝ] E} {J : X →L[ℝ] E}
    (h : ∀ x : X, Tendsto (fun s => B s x) l (𝓝 (J x))) :
    Tendsto B l (𝓝 J) := by
  let b := Module.finBasis ℝ X
  let e : (Fin (Module.finrank ℝ X) → E) ≃L[ℝ] (X →L[ℝ] E) :=
    ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have ht : Tendsto (fun s => e.symm (B s)) l (𝓝 (e.symm J)) :=
    tendsto_pi_nhds.mpr fun i => h (b i)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (e.continuous.tendsto _).comp ht

theorem secant_limit (c : Coordinates l w P raw u φ Y g)
    (h : Modulo l w u A (fun s => (φ s).derivSeries))
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i) (hz : AnalyticAt ℝ Z 0)
    (hu : ∀ v : X, ∀ j ≤ 1, Tendsto (fun s => u s j (fun _ => v)) l (𝓝 0))
    (hr : ∀ v : X, ∃ a, Expands (fun t => Z (t • v)) a ∧
      Tendsto (fun s => raw s 1 (fun _ => v)) l (𝓝 (a 1))) :
    Tendsto (fun s => origin (A s)) l (𝓝 (P.comp (fderiv ℝ Z 0))) := by
  have he : Tendsto (fun s => origin (φ s).derivSeries) l (𝓝 (P.comp (fderiv ℝ Z 0))) := by
    apply operator_limit
    intro x
    simp only [origin_deriv]
    exact first_limit c hw hz x (hu x) (hr x)
  have hg := h.origin_limit hn hw (hu 0 0 (Nat.zero_le _))
  simpa only [sub_add_cancel, zero_add] using hg.add he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
