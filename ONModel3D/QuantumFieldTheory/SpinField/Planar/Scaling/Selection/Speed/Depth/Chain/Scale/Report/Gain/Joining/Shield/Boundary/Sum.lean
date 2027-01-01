module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Packet

/-! The choice sum can be cropped to the actual child domain even when a short packet crosses its edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Turn
open Cluster (Scheme)
open Draw (choices mem_choices Covers Marked)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {m a : ℕ} {U Y : Finset Site} {S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) {x : Bundle.Pair F u r}

theorem restrict_sum (h : Supported q U x.1)
    (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0) (hc : Covers m H Y S) :
    (∑ i : ↥(choices m H S Y), Draw.selected g η q x i) =
      ∑ i : ↥(choices m H (labels H U) Y), Draw.selected g η q x i := by
  let f := fun p : Marked =>
    (Draw.price p.1 • Draw.contribution g η q Y p.1.card p) (fun _ => ((0:ℝ),x))
  have he {T : Finset (Finset Site)} (i : ↥(choices m H T Y)) :
      f i.val = Draw.selected g η q x i := by
    unfold f
    rw [Draw.contribution_eval g η q x i,ite_eq_left rfl]
  have hs (T : Finset (Finset Site)) :
      (∑ i : ↥(choices m H T Y), Draw.selected g η q x i) = ∑ p ∈ choices m H T Y, f p := by
    rw [← sum_attach (choices m H T Y) f]
    exact sum_congr rfl fun i _ => (he i).symm
  rw [hs,hs]
  symm
  refine sum_subset ?_ ?_
  · intro p hp
    obtain ⟨_,hh,hy⟩ := mem_choices.mp hp
    exact mem_choices.mpr ⟨hc p hh hy,hh,hy⟩
  intro p hp hn
  obtain ⟨_,hh,hy⟩ := mem_choices.mp hp
  exact (he ⟨p,hp⟩).trans (vanishing_choice g η h hv ⟨p,hp⟩
    (fun hs => hn (mem_choices.mpr ⟨hs,hh,hy⟩)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
