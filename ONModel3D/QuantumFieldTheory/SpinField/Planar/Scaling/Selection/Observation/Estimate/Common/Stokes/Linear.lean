module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Pairing

/-! The physical cell volume cancels the root intensity exactly.
After resolving the exterior windows one obtains the unsmoothed
mesh entry contracted against the physical strain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Mesh Response
open Response.Root (Scale)
open Ward.Detector (point)

variable {ν : Grid.Law} {n k N : ℕ} {h A : ℝ}

theorem linear_sample (W : Grid.Window) (H : Grid.Marks)
    (B : Potential) (y : Site) :
    linearArray ν W H k A B h n y =
      (n:ℝ)^3 • (fun σ => contraction (Stress.strain (velocity B) (point (mesh n) y))
        (Mesh.sample (Grid.Net.reading W ν H k) (fun _ => h) A n σ) : Observable) := by
  funext σ
  rw [linearArray,Mesh.physical,contraction_smul_right]
  rfl

theorem linear_pairing (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (B : Potential) (z : Spacing → Spacing)
    (l : Fin N → Fin 2) (x : Fin N → Site) (y : Site) :
    (mesh n).val^3 * pairing ν (linearArray ν W H k A B h n y) y (probe z n h l x) =
    ∑ v ∈ grid N n h, factor z n h v *
      moment ν l (x+v) (fun σ => contraction (Stress.strain (velocity B) (point (mesh n) y))
        (Mesh.sample (Grid.Net.reading W ν H k) (fun _ => h) A n σ)) y := by
  have hn := s.positive
  have hi := (linear_memLp s hν W H hk B y).integrable (by norm_num)
  rw [pairing_eq hν hi z hn s.spacing ((by norm_num : (1:ℝ) ≤ 4).trans s.length),Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [linear_sample,moment_smul,mesh_val hn,inv_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
