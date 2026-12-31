module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Use one punctured ball of windows for every depth of the finite
magnetic cut. A single exterior observation serves all record lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open QFTInfra.Foundation Reference
open Recovery.Layer.Match
open Stress.Multiple.Expansion.Window (kelvin)
open Shield.Frontier (Bounded)

abbrev Probe := Fin 2 × {f : RealTest // UniqueCFT.Kelvin.Good f ∧
  ∀ x ∈ tsupport ⇑f, Critical.Interaction.radius x < 1}

def direct (i : Probe) := componentTest (N := 2) i.1 i.2.val

def reflectedAt (Δ : ℝ) (i : Probe) := componentTest (N := 2) i.1 (kelvin Δ i.2.val)

variable {U : Set (Point 2)} {μ : FieldLaw 2} {Δ D : ℝ} {b : ℕ → Cut}

theorem probe (hp : Sphere.Positive μ Δ) (hc : Stress.ConformalLaw μ Δ)
    (h₀ : 0 ∉ U) (hU : ∀ x ∈ U, Critical.Interaction.radius x < 1)
    (hb : Recovery.Block.Generates U μ b)
    {g : (Probe → ℝ) → ℝ} (hg : Bounded g)
    (hd : 4*(∫ ω, g (Reflection.read (reflectedAt Δ) ω)*g (Reflection.read direct ω)
      ∂μ.toMeasure) ≤ D^2) :
    Mirror μ b (g ∘ Reflection.read (reflectedAt Δ)) D := by
  intro j
  have hi : Sphere.Inside (fun i : Probe => i.2.val) := fun i => i.2.property
  have he := radial hp hc Prod.fst hi
  let idx (i : Fin j) (k : Fin 2) : Probe :=
    ⟨k,projectTest (N := 2) k (b i.val).test,
      ⟨hasCompactSupport_projectTest (hb.1 i.val).1.1 k,fun hx =>
        h₀ ((hb.1 i.val).1.2 (tsupport_projectTest_subset (N := 2) k (b i.val).test hx))⟩,
      fun x hx => hU x ((hb.1 i.val).1.2 (tsupport_projectTest_subset (N := 2) k (b i.val).test hx))⟩
  let key (z : Probe → ℝ) (i : Fin j) :=
    if ∑ k, z (idx i k) < (b i.val).level then true else false
  refine ⟨Probe,direct,reflectedAt Δ,g,key,he,hg,?_,rfl,?_,hd⟩
  · refine Measurable.of_eval fun i => ?_
    exact Measurable.ite (measurableSet_lt (Finset.measurable_fun_sum _
      fun k _ => measurable_pi_apply (idx i k)) measurable_const) measurable_const measurable_const
  funext ω i
  have h : ∑ k, Reflection.read direct ω (idx i k) = ω (b i.val).test := by
    change (∑ k, ω (componentTest (N := 2) k (projectTest (N := 2) k (b i.val).test))) = _
    rw [← map_sum,sum_component_project]
  simp only [Function.comp_apply,key,h,Cell.read,bits]
  split <;> simp [*]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
