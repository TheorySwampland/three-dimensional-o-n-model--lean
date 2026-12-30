module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Descent

/-! Run the same sequence of observations for a stationary source and a physical chain, preserving the common coarse endpoint of each update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open Meet.Reading (record)
section
variable {ν : ProbabilityMeasure Ω} {F B : Type}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p p' : Letters F} {q q' : Letters B} {T S : Finset Site}
    {w : Price} {allow : Pair → Pair → Prop} {M : Pair} {N D k : ℕ} {η c : ℝ} {α X : ℝ} {b : Mode}

set_option maxHeartbeats 650000 in
theorem guarded_cascade (r : Route B F) (hs : Screening ν η w.h w.cost) (ha : Paid ν w r)
    (hw : Fits w α X) (hb : Guarded b ν w r)
    (hp : Strict p) (hp' : Strict p') (hh : b.ok p) (hh' : Barriers α X r p)
    (he : entries q = outputTable p r.kernel) (l' : Source ν r η p' q')
    (hm : Permits (w.scheme allow) M) (hM : M.moment 2 ≤ w.drift) (hn : Near M p p' w.h)
    (hg : Buffered T S (r.length*w.h)) (hS : S.card ≤ D) (hD : (D:ℝ) ≤ w.cap)
    (hc : Built (w.scheme allow) (data q q' S) N k c) :
    Built (w.scheme allow) (data p p' T) (N+r.length*D) (k+r.length*w.k)
      (c+r.length*w.exceptional) := by
  induction r generalizing T with
  | @last A _ _ _ _ K =>
    have hz : Link K p (pairLaw K p) q := ⟨(linked K p).both,he⟩
    change Guard b ν w A B at hb
    change ∀ z x, Link K p z x → ScreenAt z α X at hh'
    obtain ⟨z',hz'⟩ := l'.last hs hp'
    change Safe ν w A B at ha
    simp only [Route.length,one_mul,Nat.cast_one] at hg ⊢
    exact hb.pass ha hw hp hp' hh hz (hh' _ _ hz) hz' hm hM hn hg hS hD hc
  | @next A C _ _ _ _ _ _ _ _ K r ih =>
    have hz := linked K p
    change Guard b ν w A C ∧ Guarded b ν w r at hb
    change ∀ z x, Link K p z x → ScreenAt z α X ∧ Barriers α X r x at hh'
    obtain ⟨hf,hx⟩ := hh' _ _ hz
    have he' := he.trans (compose_table K p hz r.kernel).symm
    obtain ⟨z',x',hz',hx'⟩ := l'.next hs hp'
    change Safe ν w A C ∧ Paid ν w r at ha
    rw [Route.length,Nat.succ_mul] at hg
    obtain ⟨U,hU,hg'⟩ := hg.split
    have hu := ih ha.2 hb.2 (hz.next_strict hp) (hz'.link.next_strict hp') (Mode.step hh hz).2 hx he' hx'
      (hz.near hz'.link hn) hg'
    have ht := hb.1.pass ha.1 hw hp hp' hh hz hf hz' hm hM hn hU ((card_le_card hg'.subset).trans hS) hD hu
    simpa only [Route.length,Nat.succ_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
      using ht

end

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m n K D N k : ℕ} {r : Route A (Word A m)}
    {w : Price} {η κ c : ℝ} {p q : ℕ → Letters A} {W S : Finset Site}

namespace Schedule

variable {α X : ℝ} {b : Mode} (a : Schedule ν m r η w n)
    (hw : Fits w α X) (hb : Guarded b ν w r) (hκ : 0 < κ)
    (hp : Leading ν m r η κ α X b.ok K p) (hq : Backed ν m r η κ K q)
    (hd : ∀ i ≤ K, (record (p i) (q i) (box n)).moment 2 ≤ w.drift)
include a hw hb hκ hp hq hd

set_option maxHeartbeats 620000 in
theorem next {i : ℕ} (hi : i < K)
    (hg : Buffered (W.image (Block.index 0 m)) S (r.length*w.h))
    (hS : S.card ≤ D) (hD : (D:ℝ) ≤ w.cap)
    (hc : Built (boxes p q n K w.tolerance w.level) (data (p (i+1)) (q (i+1)) S) N k c) :
    Built (boxes p q n K w.tolerance w.level) (data (p i) (q i) W) (N+r.length*D)
      (k+r.length*w.k) (c+r.length*w.exceptional) := by
  rcases hp with hp | ⟨hp,he,hs⟩
  · exact a.descend hκ hp hq hd hi hg hS hD hc
  have hf : Fixed m r κ α X (p i) := by rwa [he i hi.le]
  have ho : b.ok (p i) := by rwa [he i hi.le]
  have hx := cells_pack (p i) m
  obtain ⟨l'⟩ := hq.approx i hi
  obtain ⟨x',hx',s'⟩ := l'.regroup
  have hl := hx.strict (fun S y => (pow_pos hκ _).trans_le (hf.lower.entries S y))
  have hr := hx'.strict (hq.strict hκ hi.le)
  have hn := hx.near hx' hf.homogeneous (hq.homogeneous i hi.le) a.group
  have hm : Permits (boxes p q n K w.tolerance w.level) (data (p i) (q i) (box n)) :=
    fun _ _ h h' => ⟨i,hi.le,h,h'⟩
  have he' := (he (i+1) hi).trans (he i hi.le).symm
  have h := guarded_cascade (allow := (boxes p q n K w.tolerance w.level).allowed)
    r a.screen a.paid hw hb hl hr (Mode.pack ho hx) (hf.shield _ hx)
    ((congrArg entries he').trans (hf.fixed _ hx)) s' hm (hd i hi.le) hn hg hS hD hc
  exact (h.pull (hx.unpacks hx' _ hl hr)).pull (project_data _ _ (region_image W m))

theorem mixed (hW : W ⊆ box (2^K))
    (hD : ((W.card*(2*(2*(r.length*w.h))+1)^3 : ℕ):ℝ) ≤ w.cap) :
    Built (boxes p q n K w.tolerance w.level) (data (p 0) (q 0) W)
      (1+K*(r.length*(W.card*(2*(2*(r.length*w.h))+1)^3))) (1+K*(r.length*w.k))
      (K*(r.length*w.exceptional)) := by
  let g := r.length*w.h
  let D := W.card*(2*(2*g)+1)^3
  have go (j i : ℕ) (hi : i+j = K) :
      Built (boxes p q n K w.tolerance w.level) (data (p i) (q i) (ancestors m g W i))
        (1+j*(r.length*D)) (1+j*(r.length*w.k)) (j*(r.length*w.exceptional)) := by
    induction j generalizing i with
    | zero =>
      have he : i = K := by omega
      subst i
      simp only [add_zero,Nat.cast_zero,zero_mul]
      exact launch a.tolerance (ancestors_top a.grow hW a.last)
    | succ j ih =>
      have hb := a.next (D := D) hw hb hκ hp hq hd (show i < K by omega) (ancestors_buffered a.grow g W i)
        (ancestors_card m g W (i+1)) hD (ih (i+1) (by omega))
      simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_assoc] using hb
  exact (go K 0 (Nat.zero_add K)).pull (project_data _ _ (ancestors_zero m g W))


end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
