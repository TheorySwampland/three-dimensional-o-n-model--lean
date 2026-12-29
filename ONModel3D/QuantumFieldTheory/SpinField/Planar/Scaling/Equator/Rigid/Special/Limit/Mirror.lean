module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Root

/-! Recover the unmodified lattice stencil on every fixed
fraction of the physical wall. The realization may visit a single
conformal law without convergence of all the other meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection Selection.Observation.Estimate
open Discrete.Change (Uniform VaryRoot)
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (terminal tendsto_terminal initial Table Template)
open Speed (spacing)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
    {k : ℕ} {D A C γ c H b α κ ρ : ℝ} {t : ℕ → ℝ} {hk : 4 ≤ (k:ℝ)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hA : 0 ≤ A) (ha : Parameters α κ)
    (hU : Uniform ν (Grid.gaussian ν k hk D) A C γ c H b)
    (hr : VaryRoot ν (Grid.gaussian ν k hk D) α κ A C γ c H b)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ)

include hν hS hp hA ha hU hr ht hl hs hc

theorem mirror_zero (hρ : 0 < ρ) (hu : ρ ≤ 1) (j : Fin 3) :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun i => Real.exp (t i)^4 *
      Shell.mirror ν (Displacement.divergence (V (t i)) j) (initial ρ (t i))) atTop (𝓝 0) := by
  have hn := tendsto_terminal.comp ht
  have hq := Report.Mesh.terminal hν hS hp ht hl
  have hb := Pair.bare hν hS hp hn hq hs hc (Grid.Window.standard k hk) (Grid.heights k D)
    hk hA (half_pos hρ) j
  exact Pair.real_zero (W := Grid.Window.standard k hk) (Y := Grid.heights k D)
    hν hk hA ha hU hr hρ hu ht j hb

theorem vector_zero (hρ : 0 < ρ) (hu : ρ ≤ 1) (j : Fin 3) :
    let V := trajectory ν k hk D α κ A
    Tendsto (fun i => Shell.mirror ν (vector (spacing (t i)) (V (t i)) j)
      (initial ρ (t i))) atTop (𝓝 0) := by
  intro V
  refine (mirror_zero hν hS hp hA ha hU hr ht hl hs hc hρ hu j).congr (fun i => ?_)
  simp only [vector,Shell.mirror_smul,spacing,Real.exp_neg,inv_inv,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.exp (t i)^4)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
