module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Colour
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance

/-! Finite-volume readings as random tempered distributions. Restricting
the lattice sum to the physical annulus keeps all its test values and
allows comparison of an entire real colour at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction

open Critical MeasureTheory
open QFTInfra.Foundation Uniqueness
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField latticePoint)
open Window (mesh normalized)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} (h : Realizes ν S p u Q) (t : ℝ) (n : ℕ)

def coefficient := (mesh h n).val ^ 3 * (probeUnit ν S p (mesh h n)).val

def atom (x : Site) : TemperedField :=
  (BoundedContinuousFunction.evalCLM ℝ (latticePoint (mesh h n).val x)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ ℝ)

def column (a : Fin (2 : ℕ+)) (σ : SpinConfiguration 2) : TemperedField :=
  ∑ x ∈ sites t (u n), (coefficient h n * (σ x).val a) • atom h n x

theorem column_apply (a : Fin (2 : ℕ+)) (σ : SpinConfiguration 2) (f : RealTest) :
    column h t n a σ f =
      ∑ x ∈ sites t (u n), coefficient h n * f (latticePoint (mesh h n).val x) * (σ x).val a := by
  rw [column,sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact mul_right_comm _ _ _

theorem column_continuous (a : Fin (2 : ℕ+)) : Continuous (column h t n a) := by
  unfold column
  refine continuous_finsetSum _ fun x _ => ?_
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ x).val a) :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  exact (continuous_const (y := coefficient h n) |>.mul hc).smul
    (continuous_const (y := atom h n x))

theorem column_single (a : Fin (2 : ℕ+)) : Single (sites t (u n)) a (column h t n a) := by
  refine ⟨(column_continuous ..).measurable,fun σ τ he => ?_⟩
  exact Finset.sum_congr rfl fun x hx => by rw [he x hx]

def vector (σ : SpinConfiguration 2) : Field 2 :=
  Critical.assemble (N := 2) (fun a => column h t n a σ)

theorem vector_continuous : Continuous (vector h t n) :=
  (Critical.continuous_assemble 2).comp (continuous_pi fun _ => column_continuous ..)

theorem column_eq (hS : IsRawField S) (a : Fin (2 : ℕ+))
    (σ : SpinConfiguration 2) (f : Scalar t) :
    column h t n a σ f.val = normalized h n σ (componentTest a f.val) := by
  let g := fun x : Site =>
    coefficient h n * f.val (latticePoint (mesh h n).val x) * (σ x).val a
  have hs : HasSum g (normalized h n σ (componentTest a f.val)) := by
    refine ((lattice_scaled hS (probeUnit ν S p) (mesh h n)).2 σ
      (componentTest a f.val)).congr_fun fun x => ?_
    rw [inner_componentTest]
    exact mul_assoc _ _ _
  rw [column_apply]
  symm
  refine hs.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  have he : f.val (latticePoint (mesh h n).val x) = 0 := by
    by_contra hn
    exact hx ((Annulus.all t).inside_sites h n (a,f) x hn)
  simp [g,he]

theorem vector_eq (hS : IsRawField S) (σ : SpinConfiguration 2) (g : Annulus t) :
    vector h t n σ g.val = normalized h n σ g.val := by
  rw [vector,assemble_apply]
  calc
    _ = ∑ a : Fin (2 : ℕ+), normalized h n σ
        (componentTest a (projectTest a g.val)) :=
      Finset.sum_congr rfl fun a _ => column_eq h t n hS a σ (Annulus.project g a)
    _ = _ := by rw [← map_sum,sum_component_project]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Restriction
