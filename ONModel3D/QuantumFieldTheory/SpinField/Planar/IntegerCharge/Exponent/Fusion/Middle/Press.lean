module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Test

/-! Press the two windows into independent neighborhoods of their
centers. A product limit gives a common tail for every pair of points
in the resulting regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Estimate (Pair)
open Window (Patch region)
open scoped Topology

variable {H : ℝ} {X Y : Pair}

theorem press_ne (hx : Room H X) : (press H X).NeBot := by
  have hm : Monotone (fun E : Set Pair => {w : Patch H | region w.Y ⊆ E}) :=
    fun _ _ h _ hw => Set.Subset.trans hw h
  refine (lift'_neBot_iff hm).mpr fun E he => ?_
  obtain ⟨Z,hZ,hs⟩ := Window.patch X (inter_mem he hx)
  exact ⟨⟨Z,hZ,fun x h => (hs h).2⟩,fun _ h => (hs h).1⟩

theorem press_small {E : Set Pair} (H : ℝ) (he : E ∈ 𝓝 X) :
    ∀ᶠ w in press H X, region w.Y ⊆ E :=
  mem_lift' (h := fun D => {w : Patch H | region w.Y ⊆ D}) he

theorem press_prod {D : Set (Pair × Pair)} (H : ℝ) (hd : D ∈ 𝓝 (X,Y)) :
    ∀ᶠ w in press H X ×ˢ press H Y, ∀ x ∈ region w.1.Y, ∀ y ∈ region w.2.Y, (x,y) ∈ D := by
  rw [nhds_prod_eq] at hd
  obtain ⟨U,hU,V,hV,hs⟩ := mem_prod_iff.mp hd
  filter_upwards [tendsto_fst.eventually (press_small H hU),
    tendsto_snd.eventually (press_small H hV)] with w hw hv
  exact fun _ hx _ hy => hs ⟨hw hx,hv hy⟩

theorem press_close {r : ℝ} {I : Type} {F : Filter I} {g : I → Pair × Pair → ℝ}
    (H : ℝ) (ht : Tendsto (fun a : I × (Pair × Pair) => g a.1 a.2) (F ×ˢ 𝓝 (X,Y)) (𝓝 r))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in press H X ×ˢ press H Y, ∀ᶠ i in F,
      ∀ x ∈ region w.1.Y, ∀ y ∈ region w.2.Y, |g i (x,y)-r| < ε := by
  obtain ⟨U,hU,V,hV,hs⟩ := mem_prod_iff.mp (ht (Metric.ball_mem_nhds r he))
  filter_upwards [press_prod H hV] with w hw
  filter_upwards [hU] with i hi
  intro x hx y hy
  rw [← Real.dist_eq]
  exact Metric.mem_ball.mp (hs (Set.mk_mem_prod hi (hw x hx y hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
