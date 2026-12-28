module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Wall

/-! Resolve the exterior colored product into a finite sum over the
actual lattice sites of all its windows. Integrable insertions can
be tested directly against this sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction MeasureTheory
open Response (mesh)
open Equator.Trace.Source.Local.Report
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ} {X : Observable}

def probe (z : Spacing → Spacing) (n : ℕ) (h : ℝ)
    (l : Fin m → Fin 2) (x : Fin m → Site) :=
  External.product z (mesh n) h (Ward.Detector.point (mesh n) ∘ x) l

def pairing (ν : Mesh.Grid.Law) (X : Observable) (a : Site) (Y : Observable) :=
  ∫ σ, move a X σ * Y σ ∂ν.toMeasure

def grid (m n : ℕ) (h : ℝ) :=
  Fintype.piFinset (fun _ : Fin m => windowBox n h)

def factor (z : Spacing → Spacing) (n : ℕ) (h : ℝ) (v : Fin m → Site) :=
  ∏ i, kernel n h (v i) * (z (mesh n)).val

theorem probe_eq (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2) (x : Fin m → Site) (σ : SpinConfiguration 2) :
    probe z n h l x σ =
      ∑ v ∈ grid m n h, factor z n h v * ∏ i, (σ ((x+v) i)).val (l i) := by
  simp only [probe,External.product,Function.comp_apply,signal_eq z hn hh hℓ]
  rw [Finset.prod_univ_sum (fun _ : Fin m => windowBox n h)
    (fun i v => kernel n h v * (z (mesh n)).val * (σ (x i + v)).val (l i))]
  simp only [Finset.prod_mul_distrib,factor,grid,Pi.add_apply]

theorem continuous_probe (z : Spacing → Spacing) (n : ℕ) (h : ℝ)
    (l : Fin m → Fin 2) (x : Fin m → Site) : Continuous (probe z n h l x) :=
  continuous_finsetProd Finset.univ (fun i _ => External.continuous_signal z (mesh n) h
    (Ward.Detector.point (mesh n) (x i)) (l i))

theorem factor_sum (z : Spacing → Spacing) (m n : ℕ) (h : ℝ) :
    ∑ v ∈ grid m n h, |factor z n h v| =
      ((∑ w ∈ windowBox n h, |kernel n h w|) * (z (mesh n)).val)^m := by
  have hp : 0 < (z (mesh n)).val := (z (mesh n)).property
  simp only [factor,Finset.abs_prod,abs_mul,abs_of_pos hp]
  rw [grid,← Finset.prod_univ_sum (fun _ : Fin m => windowBox n h)
    (fun _ w => |kernel n h w| * (z (mesh n)).val),Fin.prod_const,Finset.sum_mul]

theorem pairing_eq (hν : IsFreeBoundaryState betaChi ν)
    (hi : Integrable X ν.toMeasure) (z : Spacing → Spacing)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2)
    (x : Fin m → Site) (a : Site) :
    pairing ν X a (probe z n h l x) =
      ∑ v ∈ grid m n h, factor z n h v * moment ν l (x+v) X a := by
  have he (σ) :
      move a X σ * probe z n h l x σ =
      ∑ v ∈ grid m n h, factor z n h v * (move a X σ * ∏ i, (σ ((x+v) i)).val (l i)) := by
    rw [probe_eq z hn hh hℓ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  unfold pairing
  simp_rw [he]
  rw [integral_finsetSum _ (fun v _ => (moment_integrable l (x+v) hν hi a).const_mul _)]
  simp only [integral_const_mul,moment]

theorem pairing_bound (hν : IsFreeBoundaryState betaChi ν)
    (hi : Integrable X ν.toMeasure) (z : Spacing → Spacing)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2)
    (x : Fin m → Site) (a : Site) {D : ℝ}
    (hd : ∀ v ∈ grid m n h, |moment ν l (x+v) X a| ≤ D) :
    |pairing ν X a (probe z n h l x)| ≤
      ((∑ w ∈ windowBox n h, |kernel n h w|) * (z (mesh n)).val)^m * D := by
  rw [pairing_eq hν hi z hn hh hℓ,← factor_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hd v hv) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
