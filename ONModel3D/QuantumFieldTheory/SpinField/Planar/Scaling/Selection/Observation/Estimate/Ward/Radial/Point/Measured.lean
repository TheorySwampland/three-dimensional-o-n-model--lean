module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Point

/-! The two translation errors and the two strain errors are compared
in the magnetic probe unit before summing over lattice configurations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian Filter Stress.Fixed.Construction
open Equator.Trace.Source.Local.Report
open Equator.Peak.Wall (terminal)
open Discrete.Common
open Discrete.Cover (horizon)
open Discrete.Common.Stokes (windowBox kernel)
open Response (mesh)
open Speed (spacing error)
open Ward.Stream (Experiment)
open Mesh
open Mesh.Root (Nets)

variable {ν : Grid.Law} {α κ A D β P ξ σ : ℝ} {k m : ℕ}

private theorem combine {Z Y a b c d ε : ℝ} (hz : 0 ≤ Z) (he : 0 ≤ ε) (hu : ε ≤ 1/4)
    (h₁ : |Y - Z*a| ≤ ε^(2:ℝ)) (h₂ : |Y - Z*b| ≤ ε^(2:ℝ))
    (h₃ : Z * |a-c| ≤ ε^(2:ℝ)) (h₄ : Z * |b-d| ≤ ε^(2:ℝ)) :
    |Z * (d-c)| ≤ ε^(1:ℝ) := by
  have ha : |Z * a - Z * c| ≤ ε^(2:ℝ) := by
    rwa [← mul_sub,abs_mul,abs_of_nonneg hz]
  have hb : |Z * d - Z * b| ≤ ε^(2:ℝ) := by
    rwa [← mul_sub,abs_mul,abs_of_nonneg hz,abs_sub_comm]
  rw [mul_sub,Real.rpow_one]
  refine (abs_sub_le _ (Z*b) _).trans ((add_le_add hb
    ((abs_sub_le _ Y _).trans (add_le_add (by rwa [abs_sub_comm] : |Z*b - Y| ≤ ε^(2:ℝ))
      ((abs_sub_le _ (Z*a) _).trans (add_le_add h₁ ha))))).trans ?_)
  rw [Real.rpow_two]
  linarith only [mul_le_mul_of_nonneg_left hu he]

/-- The input drift is the variation of the original, unaveraged
magnetic words. The signed mass is used only to undo the two averages. -/
theorem pointwise_of_measured (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Discrete.Change.Rigid.More.Uniform m ν W k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A (terminal t)) ξ)
    (hm : 0 < m)
    (hmass : ∀ {n : ℕ} {h : ℝ}, 0 < n → 0 < h → 4 ≤ (n:ℝ)*h →
      ∑ v ∈ windowBox n h, kernel n h v = 1)
    (hprobe : ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {B : Stokes.Potential} {w : ℝ},
        Experiment n r M w u x B → ∀ l : Fin m → Fin 2,
          |External.Shell.drift ν z n h (Detector.point (mesh n) ∘ x)
            (Detector.point (mesh n) ∘ x) l -
            (z (mesh n)).val^m * drift ν l x n h| ≤ error ξ t ^ (2:ℝ)) :
    Discrete.Cover.Increment.pointwise hν W (Grid.heights k D) k α κ A ξ σ m := by
  have hd := (zero_lt_one.trans hA).le
  filter_upwards [hprobe,External.Shell.measured hν W hk hc hr hp hA hsize hβ hP hu
    hξ hξ₁ hσ hδ 2,drift_estimated hν hp hξ hξ₁ hσ hδ hm 2,
    strain_estimated hν W (Grid.heights k D) hk hp hd hξ hξ₁ hσ hδ ht hm 2,
    Stokes.scale hp hd,(Contact.tendsto_power hξ zero_lt_one).eventually_le_const
      (by norm_num : (0:ℝ) < 1/4)] with t ht₁ ht₂ ht₃ ht₄ hs he
  intro n h u r M z U x B e l
  have hm₁ := hmass hs.positive hs.spacing hs.length
  have hw := mul_nonneg hs.spacing.le (zero_le_one.trans hs.depth)
  rw [Real.rpow_one] at he
  exact combine (pow_nonneg (z (mesh n)).property.le m) (Speed.error_pos ξ t).le he
    (ht₁ e l) (ht₂ e l) (ht₃ hm₁ e l) (ht₄ hm₁ hw e l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
