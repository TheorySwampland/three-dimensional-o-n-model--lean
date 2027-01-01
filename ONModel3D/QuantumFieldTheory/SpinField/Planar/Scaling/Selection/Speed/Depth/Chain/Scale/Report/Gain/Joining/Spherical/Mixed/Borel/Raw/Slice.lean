module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Test

/-! Condition first on the number of letters, then on their chain lengths. The test functional may depend on the other side of a joint readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed
open Spherical.Mixed.Borel (Slice)
open Speed.Depth.Radial.Magnetic.Word
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {K : Kernel 2} {δ : ℝ}
    {κ : Type} [Fintype κ] {F : Frame κ}

def row (n : ℕ) (g : Graph) : Slice n :=
  if h : g.word.1 = n then h ▸ (Graph.code g).2
  else (fun _ => .inl (0,⟨1,one_pos⟩,0),⟨fun _ => Atlas.north,fun _ => Atlas.north_norm⟩)

theorem recover (g : Graph) : Graph.assemble g.word.1 (row g.word.1 g) = g := by
  rw [row,dite_eq_left rfl]
  rfl

theorem row_borel (n : ℕ) : Measurable (row n) := by
  refine Graph.measurable fun m => ?_
  by_cases h : m = n
  · subst m
    have he : row n ∘ Graph.assemble n = id := by
      funext u
      rw [Function.comp_apply,row,dite_eq_left (show (Graph.assemble n u).word.1 = n from rfl)]
      rfl
    rw [he]
    exact measurable_id
  change Measurable fun u => row n (Graph.assemble m u)
  have he (u : Slice m) : row n (Graph.assemble m u) =
      (fun _ => .inl (0,⟨1,one_pos⟩,0),⟨fun _ => Atlas.north,fun _ => Atlas.north_norm⟩) := by
    rw [row,dite_eq_right (show (Graph.assemble m u).word.1 ≠ n from h)]
  simp_rw [he]
  exact measurable_const

set_option maxHeartbeats 1600000 in
theorem slice (hx : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (F : Frame κ)
    {n : ℕ} {v : X → Slice n} {w : X → Atlas.Space}
    (hv : Measurable v) (hw : Measurable w) :
    Moving (fun t => (Graph.assemble n (v t)).state (w t) b (Grade.law K δ) D F) := by
  intro Q hQ
  let x := fun t => (v t).1
  let z := fun t => (v t).2.val
  have hz : Measurable z := measurable_subtypeVal.comp hv.snd
  let u := fun t i => item (z t i) (w t) (x t i)
  have hu : Measurable u := measurable_pi_iff.mpr fun i =>
    measurable_item ((measurable_pi_apply i).comp hz) hw ((measurable_pi_apply i).comp hv.fst)
  let make := fun (P : Fin n → ℕ) (t : X) =>
    let a := labels b F.ratio (draw P (x t)) (draw P (u t)) (fun i => z t (pick (chained P) i)) (w t)
    Source.value (Grade.law K δ) (token ℝ ∘ a) (Book.key D)
      ((b.scheme (form P)).program F.protect F.ratio.val (draw P (u t)))
  have he : Measurable fun q : (Fin n → ℕ) × X => Q q.2 (make q.1 q.2) := by
    refine measurable_from_prod_countable_right fun P => ?_
    have ht : Measurable fun t i => z t (pick (chained P) i) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp hz
    have hd := (measurable_draw P).comp hu
    exact ordered hx h (Borel.magnetic b F.ratio ((measurable_draw P).comp hv.fst) hd ht hw)
      (Book.key D) (b.scheme (form P)) F.protect F.ratio.val hd Q hQ
  have hl : Measurable fun t i => (u t i).marks :=
    measurable_pi_iff.mpr fun i => Item.measurable_marks.comp ((measurable_pi_apply i).comp hu)
  exact he.comp (hl.prodMk measurable_id)

set_option maxHeartbeats 1000000 in
theorem state (hx : Spherical.Moment.Exchangeable K)
    (h : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (F : Frame κ)
    {g : X → Graph} {w : X → Atlas.Space} (hg : Measurable g) (hw : Measurable w) :
    Moving (fun t => (g t).state (w t) b (Grade.law K δ) D F) := by
  intro Q hQ
  have he : Measurable fun q : ℕ × X =>
      Q q.2 ((Graph.assemble q.1 (row q.1 (g q.2))).state (w q.2) b (Grade.law K δ) D F) := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact slice hx h b D F ((row_borel n).comp hg) hw Q hQ
  have hn := he.comp ((measurable_length.comp (Graph.measurable_word.comp hg)).prodMk measurable_id)
  change Measurable (fun x => Q x ((Graph.assemble (g x).word.1
    (row (g x).word.1 (g x))).state (w x) b (Grade.law K δ) D F)) at hn
  simp_rw [recover] at hn
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw
end
