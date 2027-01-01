module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Catalogue

/-! The true update has the restricted finite formula and remains inside the parent domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Turn
open Cluster (Scheme)
open Draw (choices mem_choices Covers)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {m a : ℕ} {U V : Finset Site} (g : Scheme F u r H δ m a)
    (η : Wide) {x : Bundle.Pair F u r} {y : Bundle.Activity F u r}

theorem labels_include (hUV : ∀ i ∈ U, Block.index 0 m i ∈ V) :
    Draw.Includes m H (labels H U) (labels H V) := by
  intro p h hc
  refine mem_labels.mpr ⟨?_,hc.2⟩
  intro j hj
  obtain ⟨i,hi,hj⟩ := Draw.root hj
  obtain ⟨X,hX,hi⟩ := Register.mem_support.mp hi
  rw [← Block.mem_tile.mp hj]
  exact hUV i ((mem_labels.mp (h hX)).1 hi)

variable (h : Supported q U x.1) (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0)
    (hl : ∀ Y S, Covers m H Y S → Y.Nonempty →
      Bundle.view F u r (q^2) Y y = ∑ e : ↥(choices m H S Y), Draw.selected g η q x e)
include h hv hl

theorem restrict_layer (Y : Finset Site) :
    Bundle.view F u r (q^2) Y y =
      ∑ e : ↥(choices m H (labels H U) Y), Draw.selected g η q x e := by
  rcases eq_empty_or_nonempty Y with rfl | hn
  · have he : Bundle.view F u r (q^2) ∅ y = 0 := by simp [Bundle.view]
    rw [he]
    symm
    refine sum_eq_zero fun e _ => ?_
    obtain ⟨_,hc,hy⟩ := mem_choices.mp e.property
    exact (hc.2.1.ne_empty hy).elim
  have hc := covers m g.geometry.positive.le Y
  exact (hl Y _ hc hn).trans (restrict_sum g η h hv hc)

theorem supported_step (hUV : ∀ i ∈ U, Block.index 0 m i ∈ V) :
    Supported q V y := by
  intro Y hY
  rw [restrict_layer g η h hv hl]
  refine sum_eq_zero fun e _ => ?_
  obtain ⟨he,hc,hy⟩ := mem_choices.mp e.property
  have hy' := (mem_labels.mp (labels_include hUV e.val he hc)).1
  exact (hY (hy ▸ hy')).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
