module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Contract

/-! Single-site prediction of the unsmoothed tensor contribution to
the first-order Ward expansion on the actual lattice mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Mesh (depth Parameters)
open Response (mesh mesh_val)
open Equator.Peak.Wall (terminal)
open Speed (error)

variable {ν : Mesh.Grid.Law} {α κ ξ σ A : ℝ} {k : ℕ}

theorem raw_price (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A (terminal t)) ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop,
      let n := terminal t
      let L := predictionRadius ξ σ t
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
      ∀ i j : Fin 3, IsBoundedObservable (fun ω => U ω i j) ∧
        (L:ℝ)^3 * prediction (fun ω => U ω i j) L ≤ D := by
  obtain ⟨D,hD,h⟩ := measured_price ht hξ hξ₁ hσ
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,raw_close hν W H hk hp hA hξ hξ₁ hσ hδ,
    scale hp hA] with t hu hr s
  intro n L U i j
  have hv := Change.net_translates hν W H hk s.length s.depth
  exact ⟨(hv.original i j).bounded,(hr i j).trans (add_le_add (hu i j) le_rfl)⟩

theorem linear_scale {n L : ℕ} (hn : 0 < n)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (g : ℕ → ℝ)
    (B : Potential) (y : Site) :
    (mesh n).val^3 * prediction (linearArray ν W H k A B (g n) n y) L =
    prediction (fun ω => contraction (Stress.strain (velocity B)
      (Ward.Detector.point (mesh n) y)) (Mesh.sample (Mesh.Grid.Net.reading W ν H k) g A n ω)) L := by
  rw [linear_sample,prediction_smul,abs_of_pos (by positivity : 0 < (n:ℝ)^3)]
  rw [mesh_val hn,inv_pow,inv_mul_cancel_left₀ (by positivity : (n:ℝ)^3 ≠ 0)]
  rfl

theorem linear_price (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A (terminal t)) ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let b := mesh n
      let L := predictionRadius ξ σ t
      ∀ B : Potential, ∀ K : ℝ, 0 < K →
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) →
        ∀ y : Site, b.val^3 * prediction (linearArray ν W H k A B h n y) L ≤
          D*K/(L:ℝ)^3 := by
  obtain ⟨D,hD,h⟩ := raw_price hν W H hk hp hA hξ hξ₁ hσ hδ ht
  refine ⟨54*D,by positivity,?_⟩
  filter_upwards [h,radius_bounds hξ hξ₁ hσ] with t hu hr
  intro n u b L B K hK hB y
  have hL : 0 < L := (by decide : 0 < 2).trans_le hr.1
  have hn : 0 < n := hL.trans_le hr.2.1
  let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
  have hs := strain_bound B (Ward.Detector.point b y)
    (fun i j => hB i j 2 (by decide) _)
  have he := contracted U _ (by positivity) hL hs
    (fun i j => (hu i j).1) (fun i j => (hu i j).2)
  rw [linear_scale hn W H (reportScale α κ)]
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
