module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Roots
import Mathlib.Tactic.Ring

/-! A single long chain forces a member of the
predetermined family. Keep the actual path so that recording
ancestors later charges only its length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

open Sweep (Covered)

variable {h : ℕ} {w : Witness T}

/-- A chain of marked balls crossing the prescribed distance. -/
def Through (B : Balls T E) (s : State T) (m : ℕ) (z : E) (R r : ℝ) (h : ℕ) : Prop :=
  ∃ (p : T → Prop) (a b : T), Marked s p ∧ Reach B p a b ∧
    (∀ i, p i → B.radius i ≤ shrink r (m+1)) ∧ dist z (B.center a) ≤ R ∧
      (16*(h:ℝ)+4)*r ≤ dist (B.center a) (B.center b)

variable [Fintype T]

def Along (G : Grid E) (B : Balls T E) (s : State T) (m n : ℕ) (r : ℝ)
    (w : Witness T) : Prop :=
  ∃ L : List E, Short r L ∧ Spaced r L ∧ w ∈ forest G B m n r L ∧
    ∀ y ∈ L, ∃ i, (s i = .first ∨ exposed (s i)) ∧ dist y (B.center i) ≤ r

theorem Along.close (ha : Along G B s m n r w) (hr : 0 < r) (hi : i ∈ w.high) :
    ∃ j, (s j = .first ∨ exposed (s j)) ∧ dist (B.center j) (B.center i) ≤ 6*r := by
  obtain ⟨L,_,_,hw,hn⟩ := ha
  obtain ⟨y,hy,hx⟩ := forest_support hw hr (.inr hi)
  obtain ⟨j,hj,he⟩ := hn y hy
  refine ⟨j,hj,(dist_triangle (B.center j) y (B.center i)).trans ?_⟩
  rw [dist_comm (B.center j) y]
  exact (add_le_add he hx).trans_eq (by ring)

theorem Through.found (ht : Through B s m z R r h) (hr : 0 < r) (hm : 0 < m)
    (hf : ∀ i, shrink r (n+1) < B.radius i) (G : Grid E) :
    ∃ w ∈ roots G B m (n+1) z R r h, w.Found (2^m) s ∧ Along G B s m (n+1) r w := by
  obtain ⟨p,a,b,hp,hc,hd,ha,hb⟩ := ht
  obtain ⟨L,hL,hs,hv⟩ := hc.select hr (fun i hi => (hd i hi).trans (shrink_le hr _)) ha hb G
  have sp : Spaced r L := (mem_filter.mp hL).2
  obtain ⟨w,hw,he⟩ := forest_found G hm hr hp hf hd sp hv
  refine ⟨w,mem_biUnion.mpr ⟨L,hL,hw⟩,he,L,hs,sp,hw,?_⟩
  intro y hy
  obtain ⟨i,hi,hd⟩ := (hv y hy).1
  exact ⟨i,hp i hi,hd⟩

theorem Through.covered {ok : Finset T → Prop} (ht : Through B s m z R r h)
    (hr : 0 < r) (hm : 0 < m) (hf : ∀ i, shrink r (n+1) < B.radius i)
    (hv : ∀ w, Along G B s m (n+1) r w → ∀ S ⊆ w.high,
      S.card = w.tips → (∀ i ∈ S, s i = .hit) → ok S) :
    Covered (roots G B m (n+1) z R r h) (2^m) ok s := by
  obtain ⟨w,hw,he,ha⟩ := ht.found hr hm hf G
  exact ⟨w,hw,he,hv w ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
