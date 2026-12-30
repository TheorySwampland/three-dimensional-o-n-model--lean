module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The axial kernel is symmetric, and table values are translation invariant,
already on an arbitrary cluster grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian Set QFTInfra.Foundation
open Planar.Stress (position)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (Tracks Clean monic value)
open Axis.Purity.Insert (Grid)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

theorem kernel_symmetric : Table.Symmetric (normalizedKernel g.Q) := by
  intro n l x hx π
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν g.raw g.probe g.cluster
  have ht (y : Config 2 n) : Tendsto (fun i => position (g.a i) ∘ (g.cell i ∘ y)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun j => g.follows_cell (y j) (mem_univ _)
  have h₁ := axialUnit_kernel hν g.raw g.probe g.vanishing g.limit hu (l ∘ π) (hx.comp π.injective) (ht (x ∘ π))
  have h₂ := axialUnit_kernel hν g.raw g.probe g.vanishing g.limit hu l hx (ht x)
  refine tendsto_nhds_unique h₁ (h₂.congr fun i => ?_)
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  exact (Equiv.prod_comp π (fun j => (σ (g.cell i (x j))).val (l j))).symm

theorem translate_value {V : Set (Point 2)} {Z : Table} (hZ : Z ∈ Clean V) (v : Point 2) :
    value (normalizedKernel g.Q) (Table.place v Z) = value (normalizedKernel g.Q) Z := by
  let π := Grid.displaced g.cell v (fun i => g.cell i v)
  have hp : g.Follows π := g.follows_displaced g.follows_cell (g.follows_cell v (mem_univ _))
  have h₁ := Table.sample_limit hν g.raw g.probe g.vanishing g.limit (Table.clean_place v hZ)
    (ϖ := π) (fun y _ => hp y (mem_univ _))
  have h₂ := Table.sample_limit hν g.raw g.probe g.vanishing g.limit hZ
    (ϖ := g.cell) (fun y _ => g.follows_cell y (mem_univ _))
  refine tendsto_nhds_unique h₁ (h₂.congr fun i => ?_)
  change (∫ σ, g.read g.cell Z i σ ∂ν.toMeasure) = ∫ σ, g.read π (Table.place v Z) i σ ∂ν.toMeasure
  rw [g.displaced_read]
  have h := Thermal.Bond.shift_preserves hν (g.cell i v)
  have he := integral_map h.measurable.aemeasurable
    ((g.bounded g.cell Z i).1.aestronglyMeasurable (μ := ν.toMeasure.map (StatisticalMechanics.shift (g.cell i v))))
  rwa [h.map_eq] at he

variable {n : ℕ} {I : Type*} {p : Filter I} {y : I → Config 2 n} {x : Config 2 n}

theorem tends_value {V : Set (Point 2)} {Z : Table} (hZ : Z ∈ Clean V) (l : Fin n → Fin 2)
    (hx : Function.Injective x) (hv : ∀ i, x i ∉ V) (hy : Tendsto y p (𝓝 x)) :
    Tendsto (fun i => value (normalizedKernel g.Q) (monic l (y i) * Z)) p
      (𝓝 (value (normalizedKernel g.Q) (monic l x * Z))) := by
  have h : Table.Converges p (fun i => monic l (y i)) (monic l x) (range x) := by
    refine ⟨Unit, inferInstance, fun _ => n, fun _ => l, fun _ _ => 1, fun _ => 1, fun i _ => y i,
      fun _ => x, fun _ => ?_, ?_, fun _ => tendsto_const_nhds, fun _ => hy, fun _ => hx,
      fun _ j => mem_range_self j⟩ <;> rw [Fintype.sum_unique, one_smul]
  have hd : Disjoint (range x) V := Set.disjoint_left.mpr (by rintro _ ⟨j, rfl⟩; exact hv j)
  have hk : Table.Kernels p (fun _ => normalizedKernel g.Q) (normalizedKernel g.Q) :=
    fun n i _ _ hi h => (normalized_analytic hν g.raw g.probe g.cluster n i _ hi).continuousAt.tendsto.comp h
  exact (h.mul (Table.Converges.const hZ) hd).value hk (fun _ => kernel_symmetric g) (kernel_symmetric g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
