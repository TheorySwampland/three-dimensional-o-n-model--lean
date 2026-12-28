module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Combination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
import ONModel3D.QuantumFieldTheory.SpinField.Critical.BlockFourth

/-!
# Pressure estimates in the exterior law

Monotonicity of the magnetic words after cutting the inner cube
bounds each signed scalar power by the corresponding same-color
power in the original state. Summation recovers the exponential
bound without any uniform pointwise bound on a signal.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate

variable {Y : Finset Site} {c : Site → ℝ}

def Outside (q : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun j => volumeLaw betaChi (move 0 (box (φ j) \ box (4*r))) 0 (exterior 0))
      atTop (𝓝 q)

theorem outside_control (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop,
      ∃ q, ExteriorWallBound ν q 0 r D ∧ Outside q r := by
  obtain ⟨C, hC, hc⟩ := cost_inner ht
  obtain ⟨A, hA, ha⟩ := cost_outer ht
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  filter_upwards [eventually_ge_atTop 2, ha] with r hr h
  exact exterior_bound hν (by omega) hC hA (hc r hr) h 0

theorem scalar_moment (q : ProbabilityMeasure (SpinConfiguration 2)) (Y : Finset Site)
    (c : Site → ℝ) (i : Fin 2) (n : ℕ) :
    (∫ σ, scalar Y c i σ ^ n ∂q.toMeasure) =
      ∑ y : Fin n → ↥Y, (∏ j, c (y j).val) *
        spinMoment q (fun _ : Fin n => i) (fun j => (y j).val) := by
  let i' : Fin (2 : ℕ+) := i
  simpa only [weightedSpin_apply, Fin.prod_const, scalar] using!
    integral_product_weightedSpin q Y (fun _ : Fin n => i') (fun _ => c)

theorem Outside.moment (ho : Outside q r) (hν : IsFreeBoundaryState betaChi ν)
    (hy : ∀ x ∈ Y, x ∉ box (8*r)) (c : Site → ℝ) (i : Fin 2) (n : ℕ) :
    (∫ σ, scalar Y c i σ ^ n ∂q.toMeasure) ≤
      ∫ σ, scalar Y (fun y => |c y|) 0 σ ^ n ∂ν.toMeasure := by
  obtain ⟨φ, hφ, hq⟩ := ho
  rw [scalar_moment, scalar_moment]
  refine Finset.sum_le_sum fun y _ => (le_abs_self _).trans ?_
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hw : ∀ j, (y j).val - 0 ∉ box (8*r) :=
    fun j => by simpa using hy (y j).val (y j).property
  simpa only [ContactGrid.spinKernel, ContactGrid.spinWord, id_eq, one_mul, spinMoment] using!
    ContactGrid.spinKernel_outside_le hν hφ hq (y := fun j => (y j).val) hw
      id ⟨1, one_pos⟩ (fun _ => i)

theorem Outside.pressure (ho : Outside q r) (hν : IsFreeBoundaryState betaChi ν)
    (hy : ∀ x ∈ Y, x ∉ box (8*r)) (i : Fin 2)
    (hB : 0 ≤ B) (hb : spinForm ν Y (fun x => |c x|) ≤ B) (u : ℝ) :
    (∫ σ, Real.exp (u * scalar Y c i σ) ∂q.toMeasure) ≤ Real.exp (|u| ^ 2 * B) := by
  have hp := (Mesh.input_of_free hν).pressure.exp_weight_le
    (fun x => abs_nonneg (c x)) hB hb 0 |u|
  have h := pressure_of_moments (scalar_continuous Y (fun x => u * c x) i)
    (scalar_continuous Y (fun x => |u * c x|) 0)
    (ho.moment hν hy _ _)
  simp only [weightedSpin_apply, Finset.mul_sum, ← mul_assoc] at hp
  simpa only [scalar, Finset.mul_sum, abs_mul, ← mul_assoc] using! h.trans
    (by simpa only [scalar, abs_mul] using! hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
