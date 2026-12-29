module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Strain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Kernel.Mass
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point.Measured

/-! The physical strain reading recovers the central derivative
of the unaveraged word for every admissible choice of velocities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction QFTInfra.Foundation
open Trace.Source.Local.Report
open Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward
open Response (mesh)
open Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Mesh
open Mesh.Root (Nets)

variable {ν : Grid.Law} {α κ A D β P ξ σ : ℝ} {k m : ℕ}

theorem pointwise (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Discrete.Change.Rigid.More.Uniform m ν W k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A (terminal t)) ξ)
    (hm : 0 < m) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A n
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential},
        Probe n r M (h * depth A h) u x v B → ∀ l : Fin m → Fin 2,
          |(z (mesh n)).val^m * (Stream.reading ν (mesh n) U l x M B -
            work ν (mesh n) l x v)| ≤ error ξ t ^ (1:ℝ) := by
  have hd := (zero_lt_one.trans hA).le
  filter_upwards [probe_estimated hν hp hξ hξ₁ hσ hδ hm 2,
    measured hν W hk hc hr hp hA hsize hβ hP hu
    hξ hξ₁ hσ hδ 2,drift_estimated hν hp hξ hξ₁ hσ hδ hm 2,
    strain_estimated hν W (Grid.heights k D) hk hp hd hξ hξ₁ hσ hδ ht hm 2,
    Stokes.scale hp hd,(Contact.tendsto_power hξ zero_lt_one).eventually_le_const
      (by norm_num : (0:ℝ) < 1/4)] with t ht₁ ht₂ ht₃ ht₄ hs he
  intro n h u r M z U x v B e l
  have hm₁ := Radial.kernel_sum hs.positive hs.spacing
    ((by norm_num : (1:ℝ) ≤ 4).trans hs.length)
  have hw := mul_nonneg hs.spacing.le (zero_le_one.trans hs.depth)
  rw [Real.rpow_one] at he
  exact Radial.combine (pow_nonneg (z (mesh n)).property.le m) (Speed.error_pos ξ t).le he
    (ht₁ e l) (ht₂ e l) (ht₃ hm₁ e l) (ht₄ hm₁ hw e l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
