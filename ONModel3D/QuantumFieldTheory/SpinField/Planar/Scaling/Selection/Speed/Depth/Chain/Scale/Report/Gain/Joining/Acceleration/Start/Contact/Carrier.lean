module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines

/-! Every replacement stays inside the cell that already held the removed point, independently of the length of its new chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

theorem segment_local (h : Margins F T) (hf : Fit F)
    (b : End F) (q : Flow.Sphere) (n : ℕ) (j : Fin (segment F T b q n).1) :
    LocalAt F.protect F.ratio.val q ((segment F T b q n).2 j) := by
  have hl := line_in F.ratio_ge q n
  unfold segment at *
  cases j using Fin.addCases with
  | left j =>
    simp only [Flow.join,Fin.append_left]
    exact ring_local (of_fit hf) hl j
  | right j =>
    simp only [Flow.join,Fin.append_right]
    cases b with
    | inl c =>
      exact lt_of_lt_of_le ((h.leaf_inside hf _ c j).localAt (of_fit hf)) hl.le
    | inr i =>
      refine (lower_template hf (bottom F.ratio q (n+1)) i j).trans_le ?_
      exact (mul_le_of_le_one_left (bottom F.ratio q (n+1)).2.property.le
        (by norm_num : (3:ℝ)/4 ≤ 1)).trans (line_in F.ratio_ge q (n+1)).le

theorem replace (hf : Fit F) (hw : Carrier F u r X w)
    (hv : ∀ i, LocalAt F.protect F.ratio.val (socket (w.2 a)) (v.2 i))
    (hp : Proper F (Flow.join (sift Differs (w.2 a) w) v)) :
    Carrier F u r X (Flow.join (sift Differs (w.2 a) w) v) := by
  refine ⟨hp.legal,hp.tuned,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i =>
    simp only [Flow.join,Fin.append_left]
    exact hw.2.2 (back Differs (w.2 a) w i)
  | right i =>
    simp only [Flow.join,Fin.append_right]
    obtain ⟨x,hx,he⟩ := hw.2.2 a
    refine ⟨x,hx,?_⟩
    have ht := hv i
    change radius ((v.2 i).center - (w.2 a).center) +
      F.protect * (v.2 i).last F.ratio.val < (w.2 a).first at ht
    have hn := norm_sub_le_norm_sub_add_norm_sub (v.2 i).center (w.2 a).center (r • embed x)
    have hb := ((w.2 a).first_le F.ratio_ge).trans
      (le_mul_of_one_le_left ((w.2 a).last_pos F.ratio_ge).le hf.one)
    linarith only [ht,he,hn,hb,Current.Multiple.norm_le_radius ((v.2 i).center - (w.2 a).center)]

theorem output_carrier (h : Ample F T K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Carrier F u r X w) (ha : (w.2 a).marks = 0) (b : End F) (n : ℕ) :
    Carrier F u r X (output F T b n (Flow.root w (w.2 a))) := by
  have hc := proper h hf hp (w := w) ⟨hw.1,hw.2.1⟩ ha b n
  rw [output_eq h.margins] at hc ⊢
  exact replace hf hw (a := a) (segment_local h.margins hf b (socket (w.2 a)) n) hc

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
