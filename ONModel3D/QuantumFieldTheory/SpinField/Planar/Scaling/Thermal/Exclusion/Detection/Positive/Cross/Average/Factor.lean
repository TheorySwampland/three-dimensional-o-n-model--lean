module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Projected

/-! Averaging both endpoints amounts to projecting either one of
the two vectors on their common reflection plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair vacuum)
open Mixing (average averaged reflection average_depends)
open Axial (far shifted)
open Delete

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}
  {K J : Family N Axial.width} {d e : ℝ} {m j : ℕ} {i : ι}

def projected (d : ℝ) (K : Family N Axial.width) (m : ℕ) (z : ℕ × ι) : Space :=
  weight d m z.1 • wave (2^m * N z.2) (average (sample K z.1 z.2))

theorem pairing (hp : 1 ≤ 2^m * N i) :
    ⟪projected d K m (j,i),signal e J m (j,i)⟫_ℝ =
      ⟪signal d K m (j,i),projected e J m (j,i)⟫_ℝ := by
  have hx := below hp (K j i)
  have hy := below hp (J j i)
  simp only [projected,signal,sample,real_inner_smul_left,real_inner_smul_right]
  rw [← mirror (average_depends hx) hy,← mirror hx (average_depends hy),dual]

set_option maxHeartbeats 500000 in
theorem factor {X Y : Pair} (hh : 1 ≤ size (Axial.width j) (N i)) (hp : 1 ≤ 2^m*N i)
    (hx : ∀ σ, X.X σ = Axial.width j ^ (-d) * sample K j i σ)
    (hy : ∀ σ, Y.Y σ = far m ^ (2*e) * shifted N J e (far m) j i σ) :
    (∫ σ, (averaged X).X σ * (averaged Y).Y σ ∂vacuum) =
      far m ^ (e-d) * ⟪projected d K m (j,i),signal e J m (j,i)⟫_ℝ := by
  have ht := average_depends (below hp (K j i))
  change (∫ σ, average X.X σ * average Y.Y σ ∂vacuum) = _
  rw [one_side]
  simp only [projected,signal,sample,real_inner_smul_left,real_inner_smul_right]
  rw [← mirror ht (below hp (J j i)),← reflected hh hp ht]
  simp only [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Exterior.average_scale hx,hy,Axial.shifted_eq]
  rw [Cross.multiply]
  unfold sample
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
