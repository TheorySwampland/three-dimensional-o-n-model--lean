module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # Uniform removal of the translation average at the report scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem eventually_prices (hν : IsFreeBoundaryState betaChi ν) (hξ : 0 < ξ)
    (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, Leg.Prices ν (predictionRadius ξ σ t) B := by
  obtain ⟨C,hC,hP⟩ := Leg.prices hν
  have ht := (Nat.tendsto_div_const_atTop (by decide : 64 ≠ 0)).comp
    (Contact.tendsto_width hξ hξ₁ (by positivity : 0 < 2*σ))
  exact ⟨C,hC,ht.eventually hP⟩

theorem separation {r : ℕ} (hr : 24 * L ≤ r) (hx : ∀ i j, i ≠ j → (r:ℝ) ≤ ‖x i-x j‖)
    (i j : Fin m) (hij : i ≠ j) : 24*(L:ℝ) ≤ ‖x i-x j‖ :=
  le_trans (by exact_mod_cast hr) (hx i j hij)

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
      ∀ {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ},
        Experiment n r M w u x A → ∀ l : Fin m → Fin 2,
          (z (mesh n)).val^m * |drift ν l x n h - Estimate.velocity ν l x| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hk⟩ := Stokes.kernel_mass
  have hC : 0 < (m:ℝ)^2*9*(K*A₀*B)^m := by positivity
  filter_upwards [hb,velocity_cost hν hp hξ hξ₁ hσ hδ m hC p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp le_rfl] with t hs ht hg he
  intro n h u r M z hw x A w e l
  have hx := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t) (by unfold predictionRadius; omega)
    e.apart
  exact (drift_error hν hs hA hc hx e.marked hg.2.1 hg.2.2.2 hw
    (hk n he.positive h he.spacing ((by norm_num : (1:ℝ) ≤ 4).trans he.length))
    (z (mesh n)).property l).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
