module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Radius
import Mathlib.Tactic.Positivity

/-! One analytic stress insertion with any number of scalar and
magnetic marks. All components are read on the same nested mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)

include hx in
theorem measurements (i j : Fin 3) : ∃ G,
    Reads (filter u) (mesh ∘ terminal ∘ t ∘ step) (product ν (list K X v i j)) G :=
  (walls K hx v i j).reads hν Current.bounded_twist
    (tendsto_terminal.comp (g.tends.comp step_limit))

def entry (i j : Fin 3) := (measurements K hx v i j).choose

theorem reads (i j : Fin 3) :
    Reads (filter u) (mesh ∘ terminal ∘ t ∘ step) (product ν (list K X v i j))
      (entry K hx v i j) :=
  (measurements K hx v i j).choose_spec

def field (z : Config 2 m) (y : Point 2) : Stress.Tensor :=
  Matrix.of fun i j => entry K hx v i j (Fin.cons y z)

theorem moving {z : Config 2 m} {y : Point 2} (hz : Function.Injective (Fin.cons y z))
    {p : ℕ → Fin m → Site} {w : ℕ → Site}
    (hp : Tendsto (fun k => Stress.position (mesh (terminal (t (step k)))) ∘ p k) (filter u)
      (𝓝 z))
    (hw : Tendsto (fun k => Stress.position (mesh (terminal (t (step k)))) (w k)) (filter u)
      (𝓝 y)) (i j : Fin 3) :
    Tendsto (fun k => product ν (list K X v i j) k (Fin.cons (w k) (p k))) (filter u)
      (𝓝 (field K hx v z y i j)) := by
  refine (reads K hx v i j).moving (x := fun k => Fin.cons (w k) (p k)) hz ?_
  refine tendsto_pi_nhds.mpr fun a => ?_
  cases a using Fin.cases with
  | zero => simpa only [Function.comp_apply, Fin.cons_zero] using hw
  | succ a => simpa only [Function.comp_apply, Fin.cons_succ] using tendsto_pi_nhds.mp hp a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
