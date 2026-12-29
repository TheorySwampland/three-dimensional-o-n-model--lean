module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Price

/-! A single contracted tensor on the unsmoothed mesh is a bounded
local observable on the same box used to predict the magnetic legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction Filter
open Mesh (Parameters)
open Response (mesh)
open Equator.Peak.Wall (terminal)

variable {ν : Mesh.Grid.Law} {α κ ξ σ A : ℝ} {k : ℕ}

theorem contract_local (U : Raw) (T : Tensor) {L : ℕ}
    (hb : ∀ i j, IsBoundedObservable (fun ω => U ω i j))
    (hs : ∀ i j, DependsOn (fun ω => U ω i j) (box L : Set Site)) :
    IsBoundedObservable (fun ω => contraction T (U ω)) ∧
    DependsOn (fun ω => contraction T (U ω)) (box L : Set Site) := by
  refine ⟨IsBoundedObservable.sum _ (fun i => IsBoundedObservable.sum _
    (fun j => (hb i j).smul (T i j))),?_⟩
  intro ω ω' h
  exact congrArg (contraction T) (Matrix.ext fun i j => hs i j h)

theorem contract_data (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A (terminal t)) ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop,
      let n := terminal t
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
      let L := predictionRadius ξ σ t
      ∀ B : Potential, ∀ K : ℝ, 0 < K →
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) →
        ∀ y : Site,
        let X := fun ω => contraction (Stress.strain (velocity B)
          (Ward.Detector.point (mesh n) y)) (U ω)
        IsBoundedObservable X ∧ DependsOn X (box L : Set Site) ∧
          prediction X L ≤ D*K/(L:ℝ)^3 := by
  obtain ⟨D,hD,h⟩ := linear_price hν W H hk hp hA hξ hξ₁ hσ hδ ht
  refine ⟨D,hD,?_⟩
  filter_upwards [h,scale hp hA,ample hp hA hξ hξ₁ hσ hδ (le_refl 1)] with t hu s hr
  intro n U L B K hK hB y X
  rw [one_mul] at hr
  have hv := Change.net_translates hν W H hk s.length s.depth
  have hx := contract_local U (Stress.strain (velocity B) (Ward.Detector.point (mesh n) y))
    (fun i j => (hv.original i j).bounded)
    (fun i j => dependsOn_box_mono hr (hv.original i j).support)
  refine ⟨hx.1,hx.2,?_⟩
  have he := hu B K hK hB y
  rw [linear_scale s.positive W H (reportScale α κ)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
