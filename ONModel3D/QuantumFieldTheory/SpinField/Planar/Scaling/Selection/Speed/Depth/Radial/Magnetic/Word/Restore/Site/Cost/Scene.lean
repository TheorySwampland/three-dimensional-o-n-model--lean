module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Owner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cover changes the diameter by a fixed factor. Scale the enlarged integral back to the original drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost

open Critical Network
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open Network.Diagram (radius_triangle radius_distance_comm)
open Magnetic.Word.Geometry (scene Ready)
open Network.Flow.Mark (Book)
open Seed (Stencil)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {w : Contact.Words t}
    {m g j : ℕ} {ε a : ℝ}

variable {I : Type} [Fintype I] {z : I → Point 2} {s : I → ℝ}
    {u : Point 2} {H : ℝ}

theorem origin_distance (t : F.Tone) (ha : 0 < a) (u : Point 2) (i k : Fin t.val.val.1) :
    radius (origin t a u i - origin t a u k) ≤ a * F.period := by
  rw [origin,origin,← smul_sub,sub_sub_sub_cancel_right,radius_smul ha.le]
  exact mul_le_mul_of_nonneg_left
    ((Flow.distance_le_breadth F.ratio.val t.val.val.2 i k).trans t.val.property.2.2.le) ha.le

omit [Fintype I] in
theorem Covered.diameter (h : Covered z s (origin t a u) (start t a) H)
    (ha : 0 < a) (hh : 0 ≤ H) (hs : ∀ i, s i ≤ a*F.period) :
    Volume.diameter z s ≤ (2*H+1)*(a*F.period) := by
  have hp := mul_pos ha F.period_pos
  refine Volume.diameter_le _ _ (by positivity) (fun i => (hs i).trans
    (le_mul_of_one_le_left hp.le (le_add_of_nonneg_left (by positivity)))) ?_
  intro i k
  obtain ⟨p,_,hi⟩ := h i
  obtain ⟨q,_,hk⟩ := h k
  rw [radius_distance_comm] at hk
  linarith only [hi,hk,mul_le_mul_of_nonneg_left (hs i) hh,mul_le_mul_of_nonneg_left (hs k) hh,
    radius_triangle (z i) (origin t a u p) (z k),
    radius_triangle (origin t a u p) (origin t a u q) (z k),origin_distance t ha u p q]

def span (F : Flow.Frame κ) (H : ℝ) := (H+1)*(2*H+1)*F.period

theorem span_ge (F : Flow.Frame κ) (hh : 0 ≤ H) : 1 ≤ span F H :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left hh) (le_add_of_nonneg_left (by positivity))) F.period_gt.le

theorem Covered.price (h : Covered z s (origin t a u) (start t a) H)
    (ha : 0 < a) (hh : 0 ≤ H) (hp : ∀ i, 0 < s i) (hs : ∀ i, s i ≤ a*F.period) :
    Volume.omega z s (Volume.diameter z s) ≤
      ((H+1)^3 * charge F (span F H)) * F.size t := by
  have ht (i) : 0 < start t a i := mul_pos ha (Flow.Item.first_pos _)
  have hm : (H+1)*Volume.diameter z s ≤ a*span F H :=
    (mul_le_mul_of_nonneg_left (h.diameter ha hh hs) (by positivity)).trans_eq
      (by unfold span; ring)
  rw [mul_assoc]
  exact (h.omega hh hp ht (Volume.diameter_nonneg z s)).trans
    (mul_le_mul_of_nonneg_left
      ((Flow.omega_mono ht hm).trans (scaled t ha u (span_ge F hh))) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost
end
