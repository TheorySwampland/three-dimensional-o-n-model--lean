module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Ancestry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Cascade

/-! Run a cascade on each ancestor set and read the prescribed target. The count is linear in its size and polynomial in the collar width. -/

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
open Meet.Reading (record total)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m n K D N k : ℕ} {r : Route A (Word A m)}
    {w : Price} {η κ c : ℝ} {p q : ℕ → Letters A} {W S : Finset Site}

structure Schedule (ν : ProbabilityMeasure Ω) (m : ℕ) (r : Route A (Word A m)) (η : ℝ)
    (w : Price) (n : ℕ) : Prop where
  grow : 1 ≤ m
  tolerance : 0 ≤ w.tolerance
  screen : Screening ν η w.h w.cost
  paid : Paid ν w r
  group : combine w.h m ≤ n
  last : 2*(r.length*w.h)+1 ≤ n

omit [Nonempty A] in
theorem launch {ε u : ℝ} (he : 0 ≤ ε) (hS : S ⊆ box n) :
    Built (boxes p q n K ε u) (data (p K) (q K) S) 1 1 0 := by
  have hr := (project_data (p K) (q K) hS).readable
  exact start he (total _ _) (total _ _) ⟨K,le_rfl,hr,hr.view _⟩

theorem Backed.strict (h : Backed ν m r η κ K p) (hκ : 0 < κ) {i : ℕ} (hi : i ≤ K) :
    Strict (p i) := fun S y => (pow_pos hκ _).trans_le ((h.lower i hi).entries S y)

namespace Schedule

variable (a : Schedule ν m r η w n) (hκ : 0 < κ)
    (hp : Backed ν m r η κ K p) (hq : Backed ν m r η κ K q)
    (hd : ∀ i ≤ K, (record (p i) (q i) (box n)).moment 2 ≤ w.drift)
include a hκ hp hq hd

set_option maxHeartbeats 550000 in
theorem descend {i : ℕ} (hi : i < K)
    (hg : Buffered (W.image (Block.index 0 m)) S (r.length*w.h))
    (hS : S.card ≤ D) (hD : (D:ℝ) ≤ w.cap)
    (hc : Built (boxes p q n K w.tolerance w.level) (data (p (i+1)) (q (i+1)) S) N k c) :
    Built (boxes p q n K w.tolerance w.level) (data (p i) (q i) W) (N+r.length*D)
      (k+r.length*w.k) (c+r.length*w.exceptional) := by
  obtain ⟨l⟩ := hp.approx i hi
  obtain ⟨l'⟩ := hq.approx i hi
  obtain ⟨x,hx,s⟩ := l.regroup
  obtain ⟨x',hx',s'⟩ := l'.regroup
  have hl := hx.strict (hp.strict hκ hi.le)
  have hr := hx'.strict (hq.strict hκ hi.le)
  have hn := hx.near hx' (hp.homogeneous i hi.le) (hq.homogeneous i hi.le) a.group
  have hm : Permits (boxes p q n K w.tolerance w.level) (data (p i) (q i) (box n)) :=
    fun _ _ h h' => ⟨i,hi.le,h,h'⟩
  have h := cascade (allow := (boxes p q n K w.tolerance w.level).allowed)
    r a.screen a.paid hl hr s s' hm (hd i hi.le) hn hg hS hD hc
  exact (h.pull (hx.unpacks hx' _ hl hr)).pull (project_data _ _ (region_image W m))

theorem build (hW : W ⊆ box (2^K))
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
      have hb := a.descend (D := D) hκ hp hq hd (show i < K by omega) (ancestors_buffered a.grow g W i)
        (ancestors_card m g W (i+1)) hD (ih (i+1) (by omega))
      simpa only [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_assoc] using hb
  exact (go K 0 (Nat.zero_add K)).pull (project_data _ _ (ancestors_zero m g W))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
