module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Definition

/-! Either side of a moving rectangular boundary gives separated
lattice observations on the full sequence of meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2} {δ : ℝ}
    {B : ℕ → Set Site}

theorem gap_inner (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site), ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Distance.Gap (fun i => (rect (e i) : Set Site)) B := by
  obtain ⟨M,n,_,hn⟩ := scale ha hw hu hv hδ
  refine ⟨M,n,?_⟩
  filter_upwards [hn,hg] with i hi ht
  obtain ⟨hp,_,_,_,_,hl,hr,hc⟩ := hi
  exact ⟨hp,.inl (subset_box hl hr),fun x hx y hy => (far hp hc (ht x hx y hy)).le⟩

theorem gap_outer (ha : Vanishing a) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site)ᶜ, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Distance.Gap (fun i => (rect (e i) : Set Site)ᶜ) B := by
  obtain ⟨M,n,_,hn⟩ := scale ha hw hu hv hδ
  refine ⟨M,n,?_⟩
  filter_upwards [hn,hg] with i hi ht
  obtain ⟨hp,_,_,hs,_,hl,hr,hc⟩ := hi
  refine ⟨hp,.inr ?_,fun x hx y hy => (far hp hc (ht x hx y hy)).le⟩
  intro y hy
  refine subset_box hl hr (mem_rect.mpr (fun j => ?_))
  have h := mem_rect.mp (outer hs hp hc ht hy) j
  simp only [erode] at h
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
