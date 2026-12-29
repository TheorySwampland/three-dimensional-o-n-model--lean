module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Translation

/-! # Removing the kernel average uniformly over bounded velocities -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Selection Observation Estimate
open Ward Ward.Radial
open Trace.Source.Local.Report
open Discrete.Common
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh)

variable {ν : Mesh.Grid.Law} {m : ℕ}

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem drift_estimated (hν : IsFreeBoundaryState betaChi ν)
    (hp : Mesh.Parameters α κ) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      (∑ v ∈ windowBox n h, kernel n h v = 1) →
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {w : ℝ},
        Probe n r M w u x v A → ∀ l : Fin m → Fin 2,
          (z (mesh n)).val^m * |average ν l x v n h - work ν (mesh n) l x v| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hk⟩ := Stokes.kernel_mass
  have hC : 0 < (m:ℝ)^2*9*(K*A₀*B)^m := by positivity
  filter_upwards [hb,velocity_cost hν hp hξ hξ₁ hσ hδ m hC p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp le_rfl] with t hs ht hg he
  intro n h u r M z hw x v A w e l
  have hx := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t) (by unfold predictionRadius; omega)
    e.apart
  exact (drift_error hν hs hA hc hx e.speed hg.2.1 hg.2.2.2 hw
    (hk n he.positive h he.spacing ((by norm_num : (1:ℝ) ≤ 4).trans he.length))
    (z (mesh n)).property l).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
