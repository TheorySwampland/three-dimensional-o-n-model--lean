module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes
import Mathlib.Tactic.Ring

/-! Lattice magnetic words for positive-time probes. Their reflected
pairings converge to the Gram form of the limiting Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror latticePoint reflectSite)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

def value (a z : Spacing) (p : Scalar.Probe) (σ : Ω) : ℝ :=
  z.val ^ p.n * ∏ j, (σ (Collision.cell a (p.position j))).val (p.label j)

theorem continuous_value (a z : Spacing) (p : Scalar.Probe) : Continuous (value a z p) :=
  continuous_const.mul (continuous_spinProduct (N := 2) p.label fun j => Collision.cell a (p.position j))

private theorem cell_limit {a : ℕ → Spacing} (ha : Vanishing a) (x : Point 2) :
    Tendsto (fun i => position (a i) (Collision.cell (a i) x)) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => Collision.rounded_dist (a i) x) ha)

theorem eventually_local {a : ℕ → Spacing} (z : ℕ → Spacing) (p : Scalar.Probe)
    (ha : Vanishing a) :
    ∀ᶠ n in atTop, ∃ A : Finset Site,
      (A : Set Site) ⊆ {x : Site | 0 < x 0} ∧
      DependsOn (value (a n) (z n) p) (A : Set Site) := by
  classical
  have hp : ∀ᶠ n in atTop, ∀ j, 0 < Collision.cell (a n) (p.position j) 0 := by
    refine eventually_all.mpr fun j => ?_
    have ht : Tendsto (fun n => position (a n) (Collision.cell (a n) (p.position j)) 0)
        atTop (𝓝 (p.position j 0)) :=
      (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp (cell_limit ha (p.position j))
    filter_upwards [ht.eventually_const_lt (p.positive.1 j)] with n hn
    have hh : 0 < (a n).val * (Collision.cell (a n) (p.position j) 0 : ℝ) := hn
    exact Int.cast_pos.mp (pos_of_mul_pos_right hh (a n).property.le)
  filter_upwards [hp] with n hn
  let A : Finset Site := Finset.univ.image fun j : Fin p.n => Collision.cell (a n) (p.position j)
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn j
  · intro σ τ he
    unfold value
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [he _ (show Collision.cell (a n) (p.position j) ∈ (A : Set Site) from
      Finset.mem_image_of_mem _ (Finset.mem_univ j))]

private theorem position_reflect (a : Spacing) (x : Site) :
    position a (axisReflection 0 0 x) = (coordinateFieldMirror 0).reflect (position a x) := by
  change latticePoint a.val (axisReflection 0 0 x) =
    (coordinateFieldMirror 0).reflect (latticePoint a.val x)
  rw [(coordinateFieldMirror 0).reflect_grid]
  congr 1
  change axisReflection 0 0 x = reflectSite 0 x
  simp [axisReflection, reflectSite]

theorem gram {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    (h : Realization S b a z Q) (hS : IsRawField S)
    (B : Scalar.Reflection Q) (p q : Scalar.Probe) :
    Tendsto (fun n => (↑(∫ σ, value (a n) (z n) p (σ ∘ axisReflection 0 0) *
      value (a n) (z n) q σ ∂(XY.freeState (b n)).toMeasure : ℝ) : ℂ))
      atTop (𝓝 ⟪B.vector p,B.vector q⟫_ℂ) := by
  let X (n : ℕ) := Fin.append (fun j => axisReflection 0 0 (Collision.cell (a n) (p.position j)))
    (fun j => Collision.cell (a n) (q.position j))
  have hX : Tendsto (fun n => position (a n) ∘ X n) atTop (𝓝 (mirrorPair 0 p.position q.position)) := by
    refine tendsto_pi_nhds.mpr (Fin.addCases (fun j => ?_) (fun j => ?_))
    · simp only [Function.comp_apply, X, mirrorPair, Fin.append_left, position_reflect]
      exact (coordinateFieldMirror 0).reflect.continuous.continuousAt.tendsto.comp
        (cell_limit h.fine (p.position j))
    · simpa only [Function.comp_apply, X, mirrorPair, Fin.append_right] using
        cell_limit h.fine (q.position j)
  have ht := h.moving hS (Fin.append p.label q.label)
    (chart_injective (p.positive.pair q.positive)) hX
  rw [B.gram p q]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr fun n => ?_
  apply congrArg (fun t : ℝ => (t : ℂ))
  dsimp only [Function.comp_apply, X]
  erw [spinMoment_append (N := 2)]
  rw [pow_add, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [value, Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
