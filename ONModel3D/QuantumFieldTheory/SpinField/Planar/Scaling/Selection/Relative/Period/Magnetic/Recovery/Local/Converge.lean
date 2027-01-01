module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Uniform


/-! The exterior forcing converges in norm along a convergent
sequence of letter jets. This is stronger than convergence against
each fixed remote test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open Filter

theorem tendsto_multiply {X Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : (Fin k → X) → Y}
    (hf : Continuous f) {U : ℕ → Fin k → Values n X} {W : Fin k → Values n X}
    (h : ∀ i j, Tendsto (fun r => U r i j) atTop (𝓝 (W i j))) :
    Tendsto (fun r => multiply n f (U r)) atTop (𝓝 (multiply n f W)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_finsetSum _ fun σ _ => ?_
  have ht : Tendsto (fun r i => U r i (σ i)) atTop (𝓝 (fun i => W i (σ i))) :=
    tendsto_pi_nhds.mpr fun i => h i (σ i)
  exact tendsto_const_nhds.smul ((hf.tendsto _).comp ht)

variable (h : Window F q u k S a) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (V : Values n (Mass F q))

theorem Window.column_limit {U : ℕ → Fin k → Values n (Mass F q)}
    {W : Fin k → Values n (Mass F q)}
    (ht : ∀ i j, Tendsto (fun m => U m i j) atTop (𝓝 (W i j))) :
    Tendsto (fun m => h.column η hA hq V (U m)) atTop (𝓝 (h.column η hA hq V W)) := by
  refine tendsto_multiply (U := fun m => Fin.cons V (U m))
    (W := Fin.cons V W) (h.continuous η hA hq) ?_
  intro i j
  cases i using Fin.cases with
  | zero => exact tendsto_const_nhds
  | succ i => exact ht i j

variable [Fintype A] {U : ℕ → Values n (A → Mass F q)} {W : Values n (A → Mass F q)}

theorem Margin.outer_limit (g : Margin F q v u s a) (L : Layout F u u k)
    (hs : ∀ i, s ≤ (L.scale i).val) (p : A → (Fin k → A) → ℝ)
    (ht : Tendsto U atTop (𝓝 W)) :
    Tendsto (fun m => g.forcing η hA hq V (U m) L hs p) atTop
      (𝓝 (g.forcing η hA hq V W L hs p)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun c =>
    tendsto_finsetSum _ fun x _ => ?_
  have hw := (g.window L hs).window.column_limit η hA hq V
    (U := fun m i => letter (U m) (x i)) (W := fun i => letter W (x i))
    (fun i l => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht l) (x i))
  exact tendsto_const_nhds.smul (tendsto_pi_nhds.mp hw j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
