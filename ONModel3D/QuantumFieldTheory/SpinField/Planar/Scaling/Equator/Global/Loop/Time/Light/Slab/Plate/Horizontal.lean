module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ordinary.Open
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Open-path bounds for probes normal to the transfer slices -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open scoped Classical Matrix.Norms.L2Operator

/-- A probe on one cut of an open path, with a local placement and orientation. -/
structure Horizontal (n h : ℕ) where
  probe : Probe n
  pose : Pose
  cut : Fin h
  rev : Bool

namespace Horizontal

variable {n h : ℕ} {b d : ℕ+}

/-- Read two successive slices of the open path. -/
def value (M : Horizontal n h) (x : Fin (h+1) → Flat.Layer n b d) : ℂ :=
  if M.rev then M.probe.read (x M.cut.succ ∘ M.pose.reduce b d) (x M.cut.castSucc ∘ M.pose.reduce b d)
  else M.probe.read (x M.cut.castSucc ∘ M.pose.reduce b d) (x M.cut.succ ∘ M.pose.reduce b d)

/-- The norm of the open path is bounded by the ordinary transfer norm
when the incident neighborhoods at each cut are disjoint. -/
theorem open_bound {I : Type*} (S : Finset I) (M : I → Horizontal n h)
    (hreg : ∀ i ∈ S, Set.InjOn ((M i).pose.reduce b d) ↑(M i).probe.region)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).cut = (M j).cut →
      Disjoint ((M i).probe.region.image ((M i).pose.reduce b d))
        ((M j).probe.region.image ((M j).pose.reduce b d))) :
    ‖Chess.openPath (Flat.layer n b d) h (fun x => ∏ i ∈ S, (M i).value x)‖ ≤
      ‖Flat.layer n b d‖^h := by
  let W (i : ↥S) :=
    (M i).probe.mark (M i).pose b d (hreg i i.property) (M i).rev
  let p (i : ↥S) := (M i).cut
  have hW : ∀ i ∈ (Finset.univ : Finset ↥S), ∀ j ∈ (Finset.univ : Finset ↥S), i ≠ j → p i = p j →
      Disjoint (W i).support (Angular.periodNeighbourhood (W j).support) := by
    intro i _ j _ hij hp
    dsimp only [W]
    rw [Probe.mark_support, Probe.mark_support]
    exact (hsep i i.property j j.property (fun e => hij (Subtype.ext e)) hp).mono
      (Finset.image_subset_image (M i).probe.sites_subset_region)
      ((M j).pose.periodNeighbourhood_image (M j).probe.sites)
  have hf : (fun x : Fin (h+1) → Flat.Layer n b d => ∏ i ∈ S, (M i).value x) =
      fun x => ∏ i : ↥S, (W i).read (x (p i).castSucc) (x (p i).succ) := by
    funext x
    rw [← Finset.attach_eq_univ, ← Finset.prod_attach S (fun i => (M i).value x)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ((M i).probe.mark_read (M i).pose b d (hreg i i.property) (M i).rev
      (x (p i).castSucc) (x (p i).succ)).symm
  rw [hf]
  exact Angular.Mark.open_bound Finset.univ W h p hW

end Horizontal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
