module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Forest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each magnetic monomial in the cut program keeps its stored position and its own physical unit. The same aperture is valid for the inserted and the ordinary legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch)
open Product (clearance clearance_spec aperture aperture_bounds aperture_pos)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] {s : Shape} {b : Book κ} {F : Frame κ} {B : Spacing}
    {x : Diagram.Data s} {P : Cut.Program (Cut.Atom s) (Cut.Key s κ)}
    {w : Multiset (Cut.Atom s)} {f : Cut.Atom s → Prop} {p : Leg → Prop}
    {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
    {z : Point 2} {r : ℝ}
local notation "Λ" => b.labels B x
local notation "a₀" => aperture b
local notation "ε₀" => clearance b

theorem label_bound (b : Book κ) (B : Spacing) (x : Diagram.Data s) (u : Cut.Atom s) :
    16*width (aperture b) (b.labels B x u) ≤
      clearance b * Geometry.unit B.val x u := by
  rcases u with i|⟨i,j,v,k⟩
  · change 16*(aperture b * (x.1 i).2.1.val) ≤ clearance b * (x.1 i).2.1.val
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (aperture_bounds b).1 (x.1 i).2.1.property.le
  let a := Geometry.scale B.val x i j
  change 16*(aperture b * (a*b.unit.val)) ≤ clearance b * a
  rw [mul_comm a,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    rw [mul_assoc]
    exact (aperture_bounds b).2) (Geometry.scale_pos B.property x i j).le

theorem label_away {u v : Cut.Atom s} (b : Book κ)
    (h : Geometry.Apart B.val (clearance b) x u v) :
    16 * (width (aperture b) (b.labels B x u) + width (aperture b) (b.labels B x v)) ≤
      radius ((b.labels B x u).1 - (b.labels B x v).1) := by
  rw [mul_add,Book.labels,Book.labels,Cut.label_loc,Cut.label_loc]
  refine (add_le_add (label_bound b B x u) (label_bound b B x v)).trans ?_
  rw [← mul_add]
  exact h.le

theorem safe_pieces (hs : Geometry.Safe B.val (ε₀) x w)
    (hf : ∀ u ∈ w, p ((Λ) u)) :
    (w.map (token ℝ ∘ (Λ))).prod ∈ pieces (a₀) p := by
  let v := fun j : Fin w.toList.length => (Λ) (w.toList.get j)
  have hm (j : Fin w.toList.length) : w.toList.get j ∈ w :=
    Multiset.mem_toList.mp (List.get_mem _ _)
  have hn : w.toList.Nodup := by
    rw [← Multiset.coe_nodup,Multiset.coe_toList]
    exact hs.nodup
  refine Submodule.subset_span ⟨_,v,?_,fun i => hf _ (hm i),?_⟩
  · exact fun i j hij => label_away b
      (hs.apart _ (hm i) _ (hm j) (hn.injective_get.ne hij))
  exact Mark.Source.list_word ℝ (Λ) w

theorem guarded_pieces (L : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ))
    (hg : Geometry.Guard B.val (ε₀) x P f) (hf : ∀ u, f u → p ((Λ) u)) :
    Mark.Source.value L (token ℝ ∘ (Λ)) (Book.key D) P ∈ pieces (a₀) p := by
  rw [Mark.Source.expansion]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact safe_pieces (hg.free i) (fun u hu => hf u (hg.place i u hu))

def contained (c : ℝ) (z : Point 2) (r : ℝ) (v : Leg) :=
  radius (v.1-z) + width c v ≤ r

theorem label_inside {u : Cut.Atom s}
    (h : Geometry.Inside B.val (ε₀) x z r u) : contained (a₀) z r ((Λ) u) := by
  have hv := width_pos (aperture_pos b) ((Λ) u)
  have hb := label_bound b B x u
  unfold contained
  rw [Book.labels,Cut.label_loc]
  unfold Geometry.Inside at h
  rw [Book.labels] at hv hb
  linarith only [h,hv,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
