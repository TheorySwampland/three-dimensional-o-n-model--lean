module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Net

/-! A uniform physical strain estimate at the marked points of a
single lattice configuration, with the true magnetic normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Response (mesh)
open Mesh (Parameters)
open Ward.Stream (Experiment reading)
open Contact (width)
open Tail (points nodes pairWeight scale)

variable {ν : Mesh.Grid.Law} {α κ A ξ σ : ℝ} {k : ℕ}

def pointwise (hν : IsFreeBoundaryState betaChi ν) (W : Mesh.Grid.Window)
    (H : Mesh.Grid.Marks) (k : ℕ) (α κ A ξ σ : ℝ) (m : ℕ) : Prop :=
  ∀ᶠ t in atTop,
    let n := terminal t
    let h := reportScale α κ n
    let u := error ξ t ^ σ
    let r := width ξ (2*σ) t
    let M := horizon (spacing t) u
    let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
    let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
    ∀ {x : Fin m → Site} {B : Common.Stokes.Potential},
      Experiment n r M (h * Mesh.depth A h) u x B → ∀ l : Fin m → Fin 2,
        |(z (mesh n)).val^m * (reading ν (mesh n) U l x M B - Estimate.velocity ν l x)| ≤
          error ξ t ^ (1:ℝ)

theorem total_le {ι : Type*} {X : Finset ι} {c f g : ι → ℝ} {Z D E : ℝ}
    (hz : 0 < Z) (he : 0 ≤ E) (hm : ∑ x ∈ X, |c x / Z| ≤ D)
    (hf : ∀ x ∈ X, |Z * (g x - f x)| ≤ E) :
    |∑ x ∈ X, c x * (f x - g x)| ≤ D * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hm he))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have ha : |Z * (f x - g x)| ≤ E := by
    simpa only [abs_mul,abs_sub_comm (g x)] using hf x hx
  rw [show c x * (f x - g x) = c x / Z * (Z * (f x - g x)) by field_simp,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
end
