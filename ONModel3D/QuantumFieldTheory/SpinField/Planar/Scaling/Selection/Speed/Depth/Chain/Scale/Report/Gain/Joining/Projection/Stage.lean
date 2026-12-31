module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Predicted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary

/-! Interpret a prefix as a stage in the reversed history of the
translated box. Every earlier disclosure remains visible throughout
this box, including under a correction to the private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open History (Stage grade atIndex Disclosure origin)
open UniqueCFT.Report (Law)
open StatisticalMechanics (mem_move)

variable {Ω Θ A B C E : Type} {m R R' j n : ℕ} {l : List (Stage C)}
    {W : Tape Ω Θ A B C E l.length m R} {i : Cell R}

def cells {s : ℕ} (W : Tape Ω Θ A B C E s m R) (x : Ω) : Cell R → C :=
  fun a => W.cell a x

def view {s : ℕ} (W : Tape Ω Θ A B C E s m R) (hw : Trace.window n i.val ⊆ box (8*R))
    (x : Ω) : Word C n := crop hw (cells W x)

theorem center (hw : Trace.window n i.val ⊆ box (8*R)) :
    atSite hw (origin n) = i := Subtype.ext (add_zero i.val)

theorem indices (hw : Trace.window n i.val ⊆ box (8*R)) (u : Cell R → Prop) :
    (∀ k : Cell R, k.val ∈ Trace.window n i.val → u k) ↔
      ∀ z : ↥(box n), u (atSite hw z) := by
  refine ⟨fun h z => h _ ((mem_move i.val z.val).mpr z.property),?_⟩
  intro h k hk
  obtain ⟨z,hz,he⟩ := mem_map.mp hk
  exact (show atSite hw ⟨z,hz⟩ = k from Subtype.ext he) ▸ h ⟨z,hz⟩

theorem stage_key (h : Disclosure W.letter l) (hg : W.grade = grade l)
    (hw : Trace.window n i.val ⊆ box (8*R)) (j : ℕ) (t : Θ) (a : Fin l.length) (x y : Ω) :
    W.key j n t (a,i) y = W.key j n t (a,i) x ↔
      (atIndex l a).agree (Phase.before j (box n) 0 (W.phase t a + i.val))
        (view W hw y) (view W hw x) := by
  refine Tape.key_eq.trans ((indices hw _).trans ?_)
  refine forall_congr' fun z => ?_
  have hm : z.val ∈ Phase.before j (box n) 0 (W.phase t a + i.val) ↔
      W.prior j t (a,i) (atSite hw z) := by
    simp only [Phase.before,mem_filter,z.property,true_and,add_zero,add_assoc,
      Tape.prior,atSite]
  rw [History.before_iff h.order,hm,← History.grade_eq]
  simp only [Tape.known,Tape.top,Tape.value,hg,view,crop,cells,Function.comp_apply,and_assoc]

theorem inserted {V : Finset Site} (s : Stage C) (S : Finset Site)
    (v : ↥V) (x y : ↥V → C) :
    s.agree (insert v.val S) y x ↔ s.agree S y x ∧ s.read (y v) (x v) := by
  refine ⟨fun h => ⟨fun k => ⟨(h k).1,fun hk => (h k).2 (mem_insert_of_mem hk)⟩,
    (h v).2 (mem_insert_self ..)⟩,?_⟩
  rintro ⟨h,hi⟩ k
  refine ⟨(h k).1,fun hk => ?_⟩
  rcases mem_insert.mp hk with he|he
  · rwa [show k = v from Subtype.ext he]
  exact (h k).2 he

theorem stage_joint (h : Disclosure W.letter l) (hg : W.grade = grade l)
    (hw : Trace.window n i.val ⊆ box (8*R)) (j : ℕ) (t : Θ) (a : Fin l.length) (x y : Ω) :
    Trace.joint (W.key j n t (a,i)) (W.value (a,i)) y =
        (W.key j n t (a,i) x,W.value (a,i) x) ↔
      (atIndex l a).agree (insert 0 (Phase.before j (box n) 0 (W.phase t a + i.val)))
        (view W hw y) (view W hw x) := by
  rw [Trace.joint,Prod.mk.injEq,stage_key h hg hw]
  refine Iff.trans ?_ (inserted (atIndex l a) (Phase.before j (box n) 0 (W.phase t a + i.val))
    (origin n) (view W hw x) (view W hw y)).symm
  refine and_congr_right fun _ => ?_
  change W.grade a (W.cell i y) = W.grade a (W.cell i x) ↔
    (atIndex l a).read (W.cell (atSite hw (origin n)) y) (W.cell (atSite hw (origin n)) x)
  rw [hg,center hw,History.grade_eq]

variable [Fintype Ω] [Fintype Θ] [Fintype C] {J : Joint Ω Θ A B R' R}
    {P : Law (Word C n)}

private theorem mass_event {Y : Type} {u : Ω → Word C n} (hp : Image J.Q P u) (f : Ω → Y)
    (v : Y) (s : Stage C) (S : Finset Site) (x : Ω)
    (he : ∀ y, f y = v ↔ s.agree S (u y) (u x)) :
    Trace.mass univ J.Q.mass f v = s.prob P (u x) S := by
  rw [History.Stage.prob,← hp.mean,Trace.mass,Law.mean,sum_filter]
  exact sum_congr rfl fun y _ => by simp only [he y,mul_ite,mul_one,mul_zero]

theorem rate_change (h : Disclosure W.letter l) (hg : W.grade = grade l)
    (hw : Trace.window n i.val ⊆ box (8*R)) (hp : Image J.Q P (view W hw))
    (j : ℕ) (t : Θ) (a : Fin l.length) (x : Ω) :
    let S := Phase.before j (box n) 0 (W.phase t a + i.val)
    let f := (atIndex l a).prob P (view W hw x)
    (-log (W.rate J j n t (a,i) x)) = log (f S) - log (f (insert 0 S)) := by
  intro S f
  rw [Tape.rate,Trace.conditional,mass_event hp _ _ _ _ x (stage_joint h hg hw j t a x),
    mass_event hp _ _ _ _ x (stage_key h hg hw j t a x),
    Real.log_div (History.Stage.pos ..).ne' (History.Stage.pos ..).ne',neg_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
