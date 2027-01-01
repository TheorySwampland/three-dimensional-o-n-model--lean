module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Terminal

/-! Appending the inward arm does not move the site of the insertion. The witness for its provisional ball covers every new item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

variable {p : Place}

theorem shoot_carrier (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (i : Fin F.ends.count) (n : ℕ) : Carrier F u r X (added F i (p,n)) := by
  obtain ⟨x,hx,hq⟩ := h.2
  obtain ⟨_,hm⟩ := hs.ample
  refine ⟨(ht.joined i n).legal,(ht.joined i n).tuned,fun j => ?_⟩
  unfold added at *
  cases j using Fin.addCases with
  | left j =>
    simp only [Flow.join,Fin.append_left]
    exact h.1.2.2 j
  | right j =>
    simp only [Flow.join,Fin.append_right]
    refine ⟨x,hx,?_⟩
    have hl : ∀ j, LocalAt F.protect F.ratio.val p.2.2 ((shoot F i p.2.2 n).2 j) := by
      rw [shoot_eq F T]
      exact Start.Contact.segment_local hm.margins hs.fit (.inr i) _ _
    have hb := hl j
    unfold LocalAt at hb
    unfold Passage.Kept at hq
    have hh := le_mul_of_one_le_left p.2.2.2.property.le hs.fit.one
    linarith only [hb,hq,hh,norm_sub_le_norm_sub_add_norm_sub ((shoot F i p.2.2 n).2 j).center p.2.2.1 (r • embed x),
      Current.Multiple.norm_le_radius (((shoot F i p.2.2 n).2 j).center-p.2.2.1)]

theorem terminal_support (hs : Start.Contact.Setup F T u)
    (h : Passage.Registered F u r X p.2.1 p.2.2) (ht : Terminal F K p.2)
    (j : Bool) (hc : 1 ≤ c) (z : Table.Map Words) (d : Vector F)
    (f : Table.Map Flow.Family) (hf : ∀ v, Carrier F u r X v → f v = 0) :
    terminal F T K j hc z d f p = 0 := by
  rw [terminal_eval]
  have he (n : ℕ) (i : Fin F.ends.count) : depth F T K j i z f (p,n) = 0 := by
    rw [depth_eval]
    simp only [hf _ (shoot_carrier hs h ht i n),hf _ h.1,mul_zero,add_zero]
  simp only [he,mul_zero,Finset.sum_const_zero,tsum_zero]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
