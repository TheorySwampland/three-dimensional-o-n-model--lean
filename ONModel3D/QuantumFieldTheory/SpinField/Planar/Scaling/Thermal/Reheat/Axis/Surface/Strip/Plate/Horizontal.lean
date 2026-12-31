module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Horizontal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Open-path bounds for probes normal to the transfer slices -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open scoped Classical Matrix.Norms.L2Operator

open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Plate (Horizontal)

namespace Horizontal

variable (β : Length.Band) {n h : ℕ} {b d : ℕ+}

/-- Read two successive slices of the open path. -/
def value (M : Horizontal n h) (x : Fin (h+1) → Flat.Layer n b d) : ℂ :=
  if M.rev then read β M.probe (x M.cut.succ ∘ M.pose.reduce b d) (x M.cut.castSucc ∘ M.pose.reduce b d)
  else read β M.probe (x M.cut.castSucc ∘ M.pose.reduce b d) (x M.cut.succ ∘ M.pose.reduce b d)

/-- The norm of the open path is bounded by the ordinary transfer norm
when the incident neighborhoods at each cut are disjoint. -/
theorem open_bound {I : Type*} (S : Finset I) (M : I → Horizontal n h)
    (hreg : ∀ i ∈ S, Set.InjOn ((M i).pose.reduce b d) ↑(M i).probe.region)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M i).cut = (M j).cut →
      Disjoint ((M i).probe.region.image ((M i).pose.reduce b d))
        ((M j).probe.region.image ((M j).pose.reduce b d))) :
    ‖Chess.openPath (Strip.Flat.layer β n b d) h (fun x => ∏ i ∈ S, value β (M i) x)‖ ≤
      ‖Strip.Flat.layer β n b d‖^h := by
  let W (i : ↥S) :=
    mark β (M i).probe (M i).pose b d (hreg i i.property) (M i).rev
  let p (i : ↥S) := (M i).cut
  have hW : ∀ i ∈ (Finset.univ : Finset ↥S), ∀ j ∈ (Finset.univ : Finset ↥S), i ≠ j → p i = p j →
      Disjoint (W i).support (Angular.periodNeighbourhood (W j).support) := by
    intro i _ j _ hij hp
    dsimp only [W]
    rw [mark_support, mark_support]
    exact (hsep i i.property j j.property (fun e => hij (Subtype.ext e)) hp).mono
      (Finset.image_subset_image (M i).probe.sites_subset_region)
      ((M j).pose.periodNeighbourhood_image (M j).probe.sites)
  have hf : (fun x : Fin (h+1) → Flat.Layer n b d => ∏ i ∈ S, value β (M i) x) =
      fun x => ∏ i : ↥S, (W i).read (x (p i).castSucc) (x (p i).succ) := by
    funext x
    rw [← Finset.attach_eq_univ, ← Finset.prod_attach S (fun i => value β (M i) x)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (mark_read β (M i).probe (M i).pose b d (hreg i i.property) (M i).rev
      (x (p i).castSucc) (x (p i).succ)).symm
  rw [hf]
  exact Strip.Angular.Mark.open_bound Finset.univ W h p hW

end Horizontal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
