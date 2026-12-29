module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.MovingField
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Cubature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product

/-! Read the local translation shell in one angular slot. Each
lattice summand is precisely the original word with one additional
stress, translated relative to the selected centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide (bounded_shift)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Construction.Displacement.Odd (bounded_sum)
open QFTInfra.LatticeMaximalCorrelation renaming shift → shiftReading
open Cubature (cell nodes weighted)

variable {m : ℕ} {x : Fin m → Site} {X : Fin m → Probe} {W : Probe}

private theorem value_sum {J : Type} {S : Finset J} {T : J → Probe}
    (hw : IsBoundedObservable W) (hx : ∀ j, IsBoundedObservable (X j))
    (k : Fin m) (ht : ∀ j ∈ S, IsBoundedObservable (T j)) :
    value W x (Function.update X k (∑ j ∈ S, T j)) =
      ∑ j ∈ S, value W x (Function.update X k (T j)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    simpa using value_smul (x := x) (X := X) (H := W) (Y := (0:Probe)) k 0
  | @insert i S hi ih =>
    have hh (j) (hj : j ∈ S) := ht j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih hh]
    have hs := bounded_sum hh
    have he := value_sub (x := x) hx k ((ht i (Finset.mem_insert_self ..)).add hs) hs hw
    rw [add_sub_cancel_right] at he
    exact sub_eq_iff_eq_add.mp he

theorem value_fused (W : Probe) (x : Fin m → Site) (X : Fin m → Probe)
    (k : Fin m) (b : Site) (T : Probe) :
    value W x (Function.update X k (X k * shiftReading b T)) =
      value W (Fin.cons (x k + b) x : Fin (m+1) → Site)
        (Fin.cons T X : Fin (m+1) → Probe) := by
  unfold value
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : shiftReading b T (QFTInfra.Lattice.MaximalCorrelation.translate (x k) σ) =
      T (QFTInfra.Lattice.MaximalCorrelation.translate (x k + b) σ) := by
    apply congrArg T
    funext z
    exact congrArg σ (add_assoc ..).symm
  have hu := Stress.Fixed.Gap.Compact.factor x X k (X k) σ
  rw [Function.update_eq_self] at hu
  have hv : boxWord (Fin.cons (x k+b) x : Fin (m+1) → Site) (Fin.cons T X) σ =
      T (QFTInfra.Lattice.MaximalCorrelation.translate (x k+b) σ) * boxWord x X σ := by
    simp only [boxWord,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  dsimp only
  rw [Stress.Fixed.Gap.Compact.factor,hv,hu,Pi.mul_apply,he]
  ring

variable {ι : Type*} {Z : Experiment ι} {s : Marks}

def coeff (f : Point 2 → ℝ) (j : Fin 3) (y : Point 2) := fderiv ℝ f y (axis j)

def bead (Z : Experiment ι) (Y : Probe) (f : Point 2 → ℝ) (i : ι)
    (j : Fin 3) (b : Site) : Probe :=
  (cell (Z.N i) * (coeff f j (scale (Z.N i) b) * Z.unit⁻¹^3)) •
    (Y * shiftReading b (Z.T j i))

def stencil (Z : Experiment ι) (Y : ι → Probe) (R : ℝ) (f : Point 2 → ℝ) (i : ι) : Probe :=
  ∑ j, ∑ b ∈ nodes R (Z.N i), Z.bead (Y i) f i j b

theorem bead_bounded {i : ι} (ht : ∀ j, IsBoundedObservable (Z.T j i))
    {Y : Probe} (hy : IsBoundedObservable Y) (f : Point 2 → ℝ) (j : Fin 3) (b : Site) :
    IsBoundedObservable (Z.bead Y f i j b) :=
  (hy.mul (bounded_shift (ht j) b)).smul _

theorem stencil_bounded {i : ι} (ht : ∀ j, IsBoundedObservable (Z.T j i))
    {Y : ι → Probe} (hy : IsBoundedObservable (Y i)) (R : ℝ) (f : Point 2 → ℝ) :
    IsBoundedObservable (Z.stencil Y R f i) :=
  bounded_sum fun j _ => bounded_sum fun b _ => bead_bounded ht hy f j b

theorem stencil_value {i : ι} (hw : IsBoundedObservable (Z.W i))
    (hx : ∀ k, IsBoundedObservable (Z.letters s i k))
    (ht : ∀ j, IsBoundedObservable (Z.T j i)) (k : Fin (s.length+2))
    (t R : ℝ) (f : Point 2 → ℝ) :
    value (Z.W i) (Z.centers s t i)
      (Function.update (Z.letters s i) k (Z.stencil (fun a => Z.letters s a k) R f i)) =
      ∑ j, Cubature.weighted R (Z.N i) (coeff f j)
        (fun b => Z.unit⁻¹^3 * Z.gridField s t j i (Z.centers s t i k + b)) := by
  have hh (j : Fin 3) (b : Site) (_ : b ∈ nodes R (Z.N i)) :=
    bead_bounded ht (hx k) f j b
  rw [stencil,value_sum hw hx k (fun j _ => bounded_sum (hh j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [value_sum hw hx k (hh j),Cubature.weighted]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bead,value_smul,value_fused]
  simp only [gridField,fresh,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
