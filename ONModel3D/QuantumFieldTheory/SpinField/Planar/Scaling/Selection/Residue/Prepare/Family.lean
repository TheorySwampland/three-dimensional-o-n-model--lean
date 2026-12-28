module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Family

/-! Simultaneously realize the stationary letters on a ball about
the reference point. The analytic zero set can have any dimension.
The detector identity follows from its analytic arc tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Reference
open scoped Topology

variable {X κ : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {h : X → κ → ℝ} {A : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {b : ℕ} {K : Channel b A}
    {D : Detector A X} {U : X → Reader A} {G : X → Source} {p : X → Table A}

theorem family (ha : ∀ i, AnalyticAt ℝ (fun z => h z i) 0) (h₀ : h 0 = 0)
    (hp : Tests h (fun z => Admits K (U z) (G z) (p z)))
    (hd : ∀ y, AnalyticAt ℝ (fun z => p z D.sites y) 0)
    (hx : Reference.Vanishes h (fun _ : Unit => D.defect p)) :
    Nonempty (Family K D h U G p) := by
  refine simultaneous h₀ (near_zero ha h₀ hp) ?_
  have he := identity ha h₀ hx ((D.analytic_defect p hd).eventually_analyticAt.mono
    fun _ hz _ => hz)
  exact he.mono fun _ hv he => hv he ()

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
