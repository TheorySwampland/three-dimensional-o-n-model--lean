module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Active

/-! Joining different apertures on a common fine lattice leaves enough room at adjacent sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (price_pos)
open MeasureTheory
variable {B : Finset Site} (ht : 1/2+δ+u ≤ 1) (hd : Disjoint X B)
local notation "v₀" => r*(1/2+δ)

abbrev Pair (F : Frame κ) (r u δ : ℝ) (X B : Finset Site) :=
  Fiber F (r*(1/2+δ)) r X × Fiber F (r*u) r B

include g ht hd in
theorem free (w : Pair F r u δ X B) : FreePair F.protect F.ratio.val w.1.val w.2.val := by
  intro i j
  obtain ⟨x,hx,he⟩ := w.1.property.2.2 i
  obtain ⟨y,hy,hf⟩ := w.2.property.2.2 j
  have hn : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  have hh : r*(1/2+δ)+r*u ≤ ‖r • embed x - r • embed y‖ := by
    rw [← mul_add,← smul_sub,norm_smul_of_nonneg g.geometry.step.le]
    exact mul_le_mul_of_nonneg_left (ht.trans (Start.spacing hn)) g.geometry.step.le
  let c := (w.1.val.2 i).center
  let d := (w.2.val.2 j).center
  have had := (dist_triangle (r • embed x) c (r • embed y)).trans
    (add_le_add_right (dist_triangle c d (r • embed y)) _)
  rw [dist_comm (r • embed x) c] at had
  simp only [dist_eq_norm,c,d] at had
  left
  unfold Apart
  exact lt_of_lt_of_le (by linarith only [he,hf,had,hh]) (Current.Multiple.norm_le_radius _)

include g in
theorem narrow : r*u ≤ v₀ :=
  mul_le_mul_of_nonneg_left (g.small.le.trans
    (le_add_of_nonneg_right g.geometry.slack.le)) g.geometry.step.le

def mix (w : Pair F r u δ X B) : Fiber F (v₀) r (X ∪ B) :=
  ⟨_,Support.joined (w.1.property.enlarge le_rfl subset_union_left)
    (w.2.property.enlarge (narrow g) subset_union_right) (free g ht hd w)⟩

theorem measurable_mix : Measurable (mix g ht hd) :=
  (measurable_join.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))).subtype_mk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
