module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Count

/-! Record each large transition on the current finite table. At the end of a layer one pays only for the event that too many were recorded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse
open scoped Classical

structure Scheme where
  allowed : Pair → Pair → Prop
  tolerance : ℝ
  level : ℝ

variable {P D : Pair} {Y Z A : Type} {s : Scheme} {N k : ℕ} {c : ℝ}

def Builds (s : Scheme) (D : Pair) (f : D.Ω → Y) (N k : ℕ) (c : ℝ) (v : Y → ℕ) : Prop :=
  ∃ (H : History) (w : H.law.Ω → Y), Realizes H.law D w f ∧
    H.length ≤ N ∧ H.Shield s.tolerance ∧
    (∀ i < H.length, s.allowed (H.step i).joint.data (H.step i).prior.data) ∧
    risk H.law (fun x => k + v (w x) < strikes H s.level x) ≤ c

def failed (D : Pair) (u : ℝ) (f : D.Ω → Z) (a : D.Ω → A) (x : Z × A) : ℕ :=
  strike (x ∉ (view D (joint f a)).bad u ∧ x.1 ∉ (view D f).bad u)

namespace Builds

variable {f : D.Ω → Y} {v : Y → ℕ} (h : Builds s D f N k c v)
include h

theorem weaken {N' k' : ℕ} {c' : ℝ} (hN : N ≤ N') (hk : k ≤ k') (hc : c ≤ c') :
    Builds s D f N' k' c' v := by
  obtain ⟨H,w,hw,hn,hs,ha,he⟩ := h
  exact ⟨H,w,hw,hn.trans hN,hs,ha,(risk_mono fun _ _ hx =>
    lt_of_le_of_lt (Nat.add_le_add_right hk _) hx).trans (he.trans hc)⟩

theorem transfer {f' : P.Ω → Z} {v' : Z → ℕ} (g : Y → Z)
    (hr : Realizes D P (g ∘ f) f') (hv : ∀ x ∈ D.atoms, v (f x) ≤ v' (g (f x))) :
    Builds s P f' N k c v' := by
  obtain ⟨H,w,hw,hn,hs,ha,he⟩ := h
  refine ⟨H,g ∘ w,(hw.map g).trans hr,hn,hs,ha,(risk_mono ?_).trans he⟩
  intro x hx hb
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (hw.maps x hx)
  simp only [Function.comp_apply,← hz'] at hb ⊢
  exact lt_of_le_of_lt (Nat.add_le_add_left (hv z hz) k) hb

theorem map (g : Y → Z) {v' : Z → ℕ} (hv : ∀ x ∈ D.atoms, v (f x) ≤ v' (g (f x))) :
    Builds s D (g ∘ f) N k c v' :=
  h.transfer g (Realizes.refl ..) hv

theorem settle {k' : ℕ} {c' : ℝ} (hc : risk D (fun x => k' < v (f x)) ≤ c') :
    Builds s D f N (k+k') (c+c') (fun _ => 0) := by
  obtain ⟨H,w,hw,hn,hs,ha,he⟩ := h
  have hr := (hw.risk_eq (fun y => k' < v y)).trans_le hc
  refine ⟨H,w,hw,hn,hs,ha,(risk_union ?_).trans (add_le_add he hr)⟩
  intro x _ hx
  by_cases hv : k' < v (w x)
  · exact Or.inr hv
  exact Or.inl (lt_of_le_of_lt ((Nat.add_le_add_left (not_lt.mp hv) k).trans
    (Nat.le_add_right _ 0)) hx)

variable [Fintype A]

theorem read {a : D.Ω → A} (g : Y → Z)
    (hp : Positive D) (ha : Fresh D.atoms f a)
    (hw : s.allowed (view D (joint (g ∘ f) a)) (view D (g ∘ f)))
    (hl : cost D.atoms D.p f a g ≤ s.tolerance)
    (hr : cost D.atoms D.q f a g ≤ s.tolerance) :
    Builds s D (joint f a) (N+1) k c (fun z =>
      v z.1 + failed D s.level (g ∘ f) a (g z.1,z.2)) := by
  obtain ⟨H,w,hw',hn,hs,ho,he⟩ := h
  let r : Reveal H D f a := ⟨w,hw',hp,ha⟩
  refine ⟨r.history g,r.next,r.advances,Nat.succ_le_succ hn,r.shield g hs hl hr,?_,?_⟩
  · intro i hi
    change i < H.length+1 at hi
    change s.allowed (stages H r.left r.right (r.observation g) i).joint.data
      (stages H r.left r.right (r.observation g) i).prior.data
    rw [stages]
    split
    · exact ho _ ‹_›
    exact hw
  refine (risk_mono ?_).trans ((risk_first r.left r.right _).trans_le he)
  intro x _ hx
  change k + (v (w x.1) + strike ((r.observation g).good s.level x)) <
    strikes (append H r.left r.right (r.observation g)) s.level x at hx
  rw [strikes_append,← Nat.add_assoc] at hx
  exact Nat.lt_of_add_lt_add_right hx

end Builds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
