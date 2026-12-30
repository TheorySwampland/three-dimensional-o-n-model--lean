module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Height
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Continuity
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Ring

/-! Before taking the conditional expectation at the wall, the interior
test is already continuous in the spin variables. It gives a preparation
for which the joint limit with nearby letters is accessible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress Stress.Fixed NonGaussian
open Equator.Rigid (axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low sampleMesh)
open Selection.Network.Eliminate.Wall (column column_basis)
open Selection.Letter.Packet.Field.Plane (chamber)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} {S : LatticeFamily} {c : Spacing}
    {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (R : Spacing)
    (e : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))

theorem inside_continuous (z : Spacing → Spacing) (a : Spacing) (r : ℕ)
    {V : Set (QFTInfra.Foundation.Point 2)} (X : readings V) :
    Continuous (Window.inside hS z a r X).val := by
  unfold Window.inside
  split_ifs
  swap
  · exact continuous_const
  apply continuous_iff_seqContinuous.mpr
  intro x σ hx
  have ht := X.property.2.2 Unit (Measure.dirac ()) (fun n _ => field S z a (x n))
    (fun _ => field S z a σ) (fun _ => measurable_const) measurable_const (fun f =>
      tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ =>
        (((continuous_raw_eval hS f).tendsto (a,σ)).comp
          (tendsto_const_nhds.prodMk_nhds hx)).const_mul (z a).val))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [integral_const,probReal_univ,one_smul,Real.sqrt_sq_eq_abs,Real.sqrt_zero,
    Real.norm_eq_abs,Function.comp_apply] using ht.sqrt

def rawAt (i : ℕ) (a : I → ℝ) : Ω → ℝ :=
  center ν (mean turn (column e
    (fun j => Window.inside hS (axialUnit hν) (sampleMesh R i) i (F j)) (∑ j, a j • e j)).val)

local notation "P" => fun i j => Window.inside hS (axialUnit hν) (sampleMesh R i) i (F j)

theorem rawAt_eq (i : ℕ) (a : I → ℝ) :
    rawAt hν hS R e F i a = center ν (mean turn (fun σ => ∑ j, a j * ((P) i j).val σ)) := by
  have he : (column e ((P) i) (∑ j, a j • e j)).val =
      fun σ => ∑ j, a j * ((P) i j).val σ := by
    funext σ
    simp only [map_sum,map_smul,column_basis,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  rw [rawAt,he]

theorem rawAt_single (i : ℕ) (j : I) :
    rawAt hν hS R e F i (Pi.single j 1) = center ν (mean turn ((P) i j).val) := by
  rw [rawAt_eq]
  simp [Pi.single_apply]

theorem rawAt_even (i : ℕ) (a : I → ℝ) : rawAt hν hS R e F i a ∈ Even ν := by
  rw [rawAt_eq]
  exact center_even (continuous_finsetSum _ fun _ _ => continuous_const.mul
    (inside_continuous hS _ _ _ _))

theorem rawAt_support (i : ℕ) (a : I → ℝ) :
    DependsOn (rawAt hν hS R e F i a) (box i : Set Site) := by
  rw [rawAt_eq]
  exact fun _ _ hs => congrArg (· - _) (turnMean_support (fun _ _ h => sum_congr rfl
    fun j _ => congrArg (a j * ·) (((P) i j).property.2 h)) hs)

theorem rawAt_add (i : ℕ) (a b : I → ℝ) :
    rawAt hν hS R e F i (a+b) = fun σ => rawAt hν hS R e F i a σ + rawAt hν hS R e F i b σ := by
  let W (x : I → ℝ) := mean turn (fun σ => ∑ j, x j * ((P) i j).val σ)
  have hc (x : I → ℝ) : Continuous (W x) :=
    turnMean_continuous (continuous_finsetSum _ fun _ _ => continuous_const.mul
      (inside_continuous hS _ _ _ _))
  have he : W (a+b) = fun σ => W a σ + W b σ := by
    funext σ
    simp only [W,mean,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  simp only [rawAt_eq]
  change center ν (W (a+b)) = fun σ => center ν (W a) σ + center ν (W b) σ
  rw [he]
  funext σ
  simp only [center]
  rw [integral_add ((IsBoundedObservable.of_continuous (hc a)).integrable _)
    ((IsBoundedObservable.of_continuous (hc b)).integrable _)]
  ring

theorem rawAt_smul (i : ℕ) (b : ℝ) (a : I → ℝ) :
    rawAt hν hS R e F i (b • a) = fun σ => b * rawAt hν hS R e F i a σ := by
  let W (x : I → ℝ) := mean turn (fun σ => ∑ j, x j * ((P) i j).val σ)
  have he : W (b • a) = fun σ => b * W a σ := by
    funext σ
    simp only [W,mean,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    ring
  simp only [rawAt_eq]
  change center ν (W (b • a)) = fun σ => b * center ν (W a) σ
  rw [he]
  funext σ
  simp only [center]
  rw [integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
