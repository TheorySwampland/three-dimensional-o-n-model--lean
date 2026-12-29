module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import Mathlib.Tactic.Ring

/-! At a fixed mesh, compact scalar tests are exactly projections on
a sufficiently large free graph. Their tilts are measured by the
finite graph's own partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Collision (Window UnitFn)
open Current.Twist (action weight_action)
open LeeYang (projection)
open scoped Topology

def weights (z : UnitFn) (a : Spacing) (Λ : Finset Site) (f : RealTest) (i : ↥Λ) : ℝ :=
  a.val^3 * (z a).val * f (OrderedPhase.samplePoint (inverseMesh a) i.val)

def draw (S : LatticeFamily) (z : UnitFn) (a : Spacing) (Λ : Finset Site)
    (η : Pattern 2 Λ) : Field 2 := (z a).val • S a (fillRegion Λ XY.aligned η)

variable {S : LatticeFamily} {f : RealTest} (hS : IsRawField S)
    (z : UnitFn) (a : Spacing)

theorem weights_add (Λ : Finset Site) (f g : RealTest) :
    weights z a Λ (f+g) = weights z a Λ f + weights z a Λ g := by
  funext i
  simp [weights,mul_add]

theorem weights_nonneg (Λ : Finset Site) (hf : Window f) : 0 ≤ weights z a Λ f :=
  fun _ => mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hf.2 _)

include hS

theorem sample (hf : HasCompactSupport ⇑f) :
    ∀ᶠ Λ : Finset Site in atTop, ∀ (i : Fin (2:ℕ+)) (η : Pattern 2 Λ),
      draw S z a Λ η (componentTest i f) = projection (weights z a Λ f) i η := by
  obtain ⟨R,hR⟩ := OrderedPhase.exists_sample_box (inverseMesh a) f hf
  filter_upwards [eventually_ge_atTop (box R)] with Λ hΛ i η
  let σ := fillRegion Λ XY.aligned η
  have he := ((lattice_scaled hS z a).2 σ (componentTest i f)).unique
    (hasSum_sum_of_ne_finset_zero (s := Λ) fun x hx => by
      have hz := hR x (fun h => hx (hΛ h))
      rw [samplePoint_inverseMesh] at hz
      rw [inner_componentTest,hz,zero_mul,mul_zero])
  refine he.trans ?_
  rw [← Finset.sum_coe_sort,projection]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : σ x.val = η x := dite_eq_left x.property
  rw [inner_componentTest,hx,weights,samplePoint_inverseMesh]
  simp only [mul_assoc]

theorem expectation (Λ : Finset Site) {F : Field 2 → ℝ} (hF : Continuous F) :
    (∫ ω, F ω ∂(law (XY.freeLaw betaChi Λ) S z a).toMeasure) =
      finiteExpectation betaChi Λ 0 (fun η => F (draw S z a Λ η)) := by
  have hd := (lattice_scaled hS z).continuous a
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map hd.measurable.aemeasurable
    hF.aestronglyMeasurable]
  exact integral_volumeLaw betaChi Λ 0 XY.aligned ⟨_,hF.comp hd⟩

omit hS in
theorem quotient {Λ : Finset Site} (w : ↥Λ → ℝ) (F : Pattern 2 Λ → ℝ) :
    finiteExpectation betaChi Λ 0 (fun η => F η * Real.exp (projection w 0 η)) /
      finiteExpectation (N := 2) betaChi Λ 0 (fun η => Real.exp (projection w 0 η)) =
        LeeYang.mean (action Λ w) F := by
  rw [LeeYang.mean,LeeYang.partition,finiteExpectation,finiteExpectation,
    div_div_div_cancel_right₀ (StatisticalMechanics.partition_pos (N := 2) betaChi Λ 0).ne']
  simp only [weight_action]
  congr 1
  · refine integral_congr_ae (.of_forall fun η => ?_)
    ring
  · refine integral_congr_ae (.of_forall fun η => ?_)
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe.Box
end
