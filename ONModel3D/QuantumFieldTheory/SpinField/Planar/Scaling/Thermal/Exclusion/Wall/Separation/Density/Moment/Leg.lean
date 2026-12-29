module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition

/-! Powers of a vector window split into component products,
including the empty product, both before and after passage to L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

open Recovery.Block (Inside)

variable {f : SpinTest 2} {n : ℕ}

def leg (f : SpinTest 2) (v : Fin n → Fin 2) : Block :=
  ⟨n,v,fun i => projectTest (N := 2) (v i) f⟩

theorem leg_within (hf : Inside O f) (v : Fin n → Fin 2) :
    Within O (leg f v) :=
  fun i => ⟨hasCompactSupport_projectTest hf.1 (v i),
    (tsupport_projectTest_subset (N := 2) (v i) f).trans hf.2⟩

def word (a : Block) (ω : Field 2) : ℝ := ∏ i, ω (a.tests i)

theorem expand (ω : Field 2) (f : SpinTest 2) (n : ℕ) :
    (ω f)^n = ∑ v : Fin n → Fin 2, word (leg f v) ω := by
  have hp : ω f = ∑ j : Fin 2, ω (componentTest j (projectTest (N := 2) j f)) := by
    rw [← map_sum]
    exact congrArg ω (sum_component_project f).symm
  rw [hp,← Fin.prod_const]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun _ j => ω (componentTest j (projectTest (N := 2) j f)))

def power (hm : HasProducts Q) (Δ : ℝ) (hf : Inside (outside x r) f) (n : ℕ) :
    outerSpace hm Δ x r :=
  ∑ v : Fin n → Fin 2, product hm Δ (leg_within hf v)

theorem power_eq (hm : HasProducts Q) (Δ : ℝ) (hf : Inside (outside x r) f) (n : ℕ) :
    (power hm Δ hf n : Space Q) = Stress.Shear.Net.Law.product hm (fun _ : Fin n => f) := by
  rw [Stress.Shear.Net.Law.product_component,power,Submodule.coe_sum]
  rfl

theorem power_ae (hm : HasProducts Q) (Δ : ℝ) (hf : Inside (outside x r) f) (n : ℕ) :
    ∀ᵐ ω ∂Q.toMeasure, (power hm Δ hf n : Space Q) ω = (ω f)^n := by
  rw [power_eq]
  filter_upwards [Stress.Shear.Net.Law.product_ae hm (fun _ : Fin n => f)] with ω he
  rw [he,Fin.prod_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
