module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Path
import Mathlib.Tactic.Linarith

/-! Follow a long chain starting anew after the last
visit to each chosen neighborhood. This produces a separated
path on the fixed grid without choosing a color class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

variable {q : T → Prop}

def Visit (B : Balls T E) (p : T → Prop) (r : ℝ) (z : E) : Prop :=
  (∃ i, p i ∧ dist z (B.center i) ≤ r) ∧ Span B p z r

theorem Visit.mono (h : Visit B p r z) (hp : ∀ i, p i → q i) : Visit B q r z := by
  obtain ⟨⟨i,hi,hz⟩,a,b,hc,ha,hb⟩ := h
  exact ⟨⟨i,hp i hi,hz⟩,a,b,hc.mono hp,ha,hb⟩

theorem Reach.visit (h : Reach B p a b) (ha : dist z (B.center a) ≤ r)
    (hb : 2*r ≤ dist z (B.center b)) : Visit B p r z :=
  ⟨⟨a,h.initial,ha⟩,a,b,h,ha.trans (le_add_of_nonneg_right (B.positive a).le),
    hb.trans (le_add_of_nonneg_right (B.positive b).le)⟩

private theorem follow (G : Grid E) (B : Balls T E) (hr : 0 < r) (n : ℕ) :
    ∀ (p : T → Prop) (z : E) (a b : T), Reach B p a b → (∀ i, p i → B.radius i ≤ r) →
      dist z (B.center a) ≤ r → (16*(n:ℝ)+3)*r ≤ dist z (B.center b) →
      ∃ L, z::L ∈ walks G r n z ∧ Spaced r (z::L) ∧ Short r (z::L) ∧
        ∀ y ∈ z::L, Visit B p r y := by
  induction n with
  | zero =>
    intro p z a b h _ ha hb
    have hv := h.visit ha (by push_cast at hb; linarith only [hr,hb])
    exact ⟨[],by simp [walks],by simp [Spaced],.singleton _,by simpa using hv⟩
  | succ n ih =>
    intro p z a b h hd ha hb
    rw [Nat.cast_succ] at hb
    have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le
    have hz := h.visit ha (by linarith only [hr,hb,h₀])
    obtain ⟨c,hc,ht⟩ := h.exit hd (z := z) (r := 12*r)
      (by linarith only [hr,ha]) (by linarith only [hr,hb,h₀])
    obtain ⟨y,hy,he⟩ := G.close (z := z) (x := B.center c) (R := 14*r)
      (by linarith only [hc]) hr
    have hl : dist z y ≤ 15*r := by
      linarith only [hc,he,dist_comm y (B.center c),dist_triangle z (B.center c) y]
    obtain ⟨L,hL,hs,hl',hv⟩ := ih _ y c b ht (fun i hi => hd i hi.1) he
      (by linarith only [hr,hb,hl,dist_triangle z y (B.center b)])
    refine ⟨y::L,?_,?_,List.isChain_cons_cons.mpr ⟨hl,hl'⟩,?_⟩
    · rw [walks]
      exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨_,hL,rfl⟩⟩
    · refine List.pairwise_cons.mpr ⟨?_,hs⟩
      intro w hw
      obtain ⟨i,⟨_,hi⟩,hw'⟩ := (hv w hw).1
      linarith only [hr,hi,hw',dist_triangle z w (B.center i)]
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact hz
    exact (hv w hw).mono fun _ hi => hi.1

theorem Reach.select (h : Reach B p a b) (hr : 0 < r) (hd : ∀ i, p i → B.radius i ≤ r)
    (ha : dist z (B.center a) ≤ R)
    (hb : (16*(n:ℝ)+4)*r ≤ dist (B.center a) (B.center b)) (G : Grid E) :
    ∃ L ∈ paths G z R r n, Short r L ∧ ∀ y ∈ L, Visit B p r y := by
  obtain ⟨y,hy,he⟩ := G.close ha hr
  obtain ⟨L,hL,hs,ht,hv⟩ := follow G B hr n p y a b h hd he
    (by linarith only [hb,he,dist_comm y (B.center a),
      dist_triangle (B.center a) y (B.center b)])
  exact ⟨y::L,mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hy,hL⟩,hs⟩,ht,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
