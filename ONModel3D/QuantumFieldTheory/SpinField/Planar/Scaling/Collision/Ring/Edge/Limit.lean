module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Oscillation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! A single pair of physical neighborhoods works for all sufficiently
fine dyadic meshes. Consequently the two sites may move independently
along any filter on which the mesh index tends to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point unit unit_zero)
open Harmonic.Magnetic (mesh vanishing)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ} {x y : Point 2}

theorem link_near (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hx : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link ν z n i j - powerKernel Δ x y| < ε := by
  obtain ⟨δ,hδ,ho⟩ := h.oscillation x y hx (half_pos hε)
  have hm : Tendsto mesh atTop atBot := Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)
  have ht := (hg.tendsto_grid hx).comp hm
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm.eventually ho,(unit_zero tendsto_id).eventually_le_const hδ,
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hos hu hn i j hi hj
  have hs : |link ν z n i j - grid ν z (mesh n) x y| ≤ ε / 2 :=
    hos i j (cell (mesh n) x) (cell (mesh n) y) hi hj
      ((rounded_dist _ _).trans hu) ((rounded_dist _ _).trans hu)
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hs hn).trans_eq (add_halves ε))

theorem tendsto_link_of (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hx : x ≠ y) {α : Type*} {f : Filter α} {v : α → ℕ} (hv : Tendsto v f atTop)
    {X Y : α → Site} (hX : Tendsto (fun i => point (v i) (X i)) f (𝓝 x))
    (hY : Tendsto (fun i => point (v i) (Y i)) f (𝓝 y)) :
    Tendsto (fun i => link ν z (v i) (X i) (Y i)) f (𝓝 (powerKernel Δ x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := link_near h hg hx hε
  filter_upwards [hv.eventually he,Metric.tendsto_nhds.mp hX _ hδ,
    Metric.tendsto_nhds.mp hY _ hδ] with i hi hiX hiY
  rw [Real.dist_eq]
  exact hi _ _ hiX.le hiY.le

theorem tendsto_link (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hx : x ≠ y)
    {X Y : ℕ → Site} (hX : Tendsto (fun n => point n (X n)) atTop (𝓝 x))
    (hY : Tendsto (fun n => point n (Y n)) atTop (𝓝 y)) :
    Tendsto (fun n => link ν z n (X n) (Y n)) atTop (𝓝 (powerKernel Δ x y)) :=
  tendsto_link_of h hg hx tendsto_id hX hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
