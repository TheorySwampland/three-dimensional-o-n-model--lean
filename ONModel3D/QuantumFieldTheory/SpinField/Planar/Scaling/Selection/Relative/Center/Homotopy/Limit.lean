module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Radial
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Limits in a bounded polynomial degree

The finitely many interpolation values determine every point of the
limit path. The values need not converge uniformly in the parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Radial

open Filter Finset
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
  {ι : Type*} {l : Filter ι} {n : ℕ} {u : ι → ℝ → E} {f : ℝ → E}

/-- Convergence at just the interpolation nodes suffices for existence
of a limit in the original space. -/
theorem finite_limit (h : ∀ᶠ i in l, Radial n (u i)) (v : Fin (n+1) → E)
    (hv : ∀ j, Tendsto (fun i => u i (Quadrature.node n j)) l (𝓝 (v j))) :
    ∃ g : ℝ → E, Radial n g ∧ ∀ t : ℝ, Tendsto (fun i => u i t) l (𝓝 (g t)) := by
  obtain ⟨w,hw⟩ := interpolate n E
  let p (j : ℕ) := ∑ i, w j i • v i
  refine ⟨fun t => ∑ j ∈ range (n+1), t^j • p j,⟨p,fun _ => rfl⟩,?_⟩
  intro t
  have ha (j : ℕ) : Tendsto (fun a => ∑ i, w j i • u a (Quadrature.node n i))
      l (𝓝 (p j)) := tendsto_finsetSum _ fun i _ => (hv i).const_smul _
  exact (tendsto_finsetSum _ fun j _ => (ha j).const_smul (t^j)).congr'
    (h.mono fun _ hi => (hw hi t).symm)

/-- A pointwise limit has the original degree bound in any Hausdorff
module with continuous sums and scalar multiplication by constants. -/
theorem limit [l.NeBot] [T2Space E] (h : ∀ i, Radial n (u i))
    (ht : ∀ t, Tendsto (fun i => u i t) l (𝓝 (f t))) : Radial n f := by
  obtain ⟨g,hg,hg'⟩ := finite_limit (Eventually.of_forall h)
    (fun j => f (Quadrature.node n j)) (fun _ => ht _)
  rwa [show f = g from funext fun t => tendsto_nhds_unique (ht t) (hg' t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Radial
