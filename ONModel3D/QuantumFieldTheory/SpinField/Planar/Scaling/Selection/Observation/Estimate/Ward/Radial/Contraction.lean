module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Strain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Translation

/-! # Uniform removal of the strain average at the report scale -/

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

theorem strain_estimated (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Mesh.Parameters α κ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d (terminal t)) ξ)
    (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      (∑ v ∈ windowBox n h, kernel n h v = 1) →
      ∀ {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ},
        0 ≤ w → Experiment n r M w u x A → ∀ l : Fin m → Fin 2,
          (z (mesh n)).val^m * |averaged ν U l x n h M A -
            reading ν (mesh n) U l x M A| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hK'⟩ := Stokes.kernel_mass
  obtain ⟨D,hD,hf⟩ := Stokes.contract_data hν W H hk hp hd hξ hξ₁ hσ hδ ht
  have hcost := Stream.cost_pos m
  have hC : 0 < (m:ℝ)*3*A₀*D*Stream.cost m*(K*A₀*B)^m := by positivity
  filter_upwards [hb,strain_cost hν hp hξ hξ₁ hσ hδ m hC p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp hd,hf] with t hs hv hg he hh
  intro n h u r M z U hmass x A w hw e l
  have hpu : 0 < u := Real.rpow_pos_of_pos (Speed.error_pos ξ t) _
  have hsep := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t)
    (by unfold predictionRadius; omega) e.apart
  have hy (y) (hy : y ∈ active M r x) := (Stokes.active_distance
    (ξ := ξ) (σ := σ) (t := t) e.apart hy).2
  have hg' := (Nat.le_succ _).trans hg.2.1
  exact (strain_error hν hs hA hc hw e hsep hy hg' hg.2.2.2 hmass
    (hK' n he.positive h he.spacing ((by norm_num : (1:ℝ) ≤ 4).trans he.length))
    (z (mesh n)).property hD hpu
    (hh A (Stream.cost m*u^(-13:ℝ)) (by positivity) e.bound) l).trans hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
