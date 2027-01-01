module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! Relate outputs before the mark is inserted. A row test needs
agreement only on diagrams supported by their updated registers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

open Precision.Seed (Bare valid mark reduce)
open Precision.Seed.Bare (track)
open Precision.Count (Connected)

def RowTest (a : Wide) (g : Group3) (x : Token F u r X) (y : Token F u r Y)
    (f : Table.Map (Site × Fiber F u r X)) (h : Table.Map (Site × Fiber F u r Y)) :=
  ∀ (p : Site × Fiber F u r X) (q : Site × Fiber F u r Y),
    p.2 ∈ valid (track (tag x) p).1 → q.2 ∈ valid (track (tag y) q).1 →
    site g.1 p.1 = q.1 → (nodes p.2.val).image (item g) = nodes q.2.val →
    Slot.price F a.val p.2.val * f p =
      polarity g.2 p.2.val * (Slot.price F a.val q.2.val * h q)

def Moves (g : Group3) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ B) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i x y, Match g x y →
    ∀ f h, RowTest a g x y f h →
    Slot.price F a.val (chart x).val * N.eval _ (D.run a i (chart x)) f =
      polarity g.2 (chart x).val * (Slot.price F a.val (chart y).val * N.eval _ (E.run a i (chart y)) h)

theorem tracked (e : X.image (site g.1) = Y) {x : Token F u r X} {y : Token F u r Y}
    (h : Match g x y)
    {p : Site × Fiber F u r X} {q : Site × Fiber F u r Y} (he : site g.1 p.1 = q.1) :
    (track (tag x) p).1.image (site g.1) = (track (tag y) q).1 := by
  have hm : q.1 ∈ Y ↔ p.1 ∈ X := by
    have hu (z : Site) : z ∈ Y ↔ z ∈ X.image (site g.1) := by rw [e]
    rw [← he,hu]
    refine ⟨fun hi => ?_,fun hi => mem_image_of_mem _ hi⟩
    obtain ⟨z,hz,hh⟩ := mem_image.mp hi
    exact (site g.1).injective hh ▸ hz
  simp only [track,hm]
  split
  · rw [image_insert,h.1,he]
  exact h.1

theorem unmarked {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    (e : X.image (site g.1) = Y) (ho : Moves g D E) :
    Rotates g D.unmarked E.unmarked := by
  intro a ha hb i x y h f v hv
  simp only [Bare.unmarked,reduce,Bare.visit,mark,map_smul,_root_.smul_apply,
    smul_eq_mul,N.eval_reindex,mul_assoc]
  refine ho a ha hb i x y h _ _ ?_
  intro p q hp hq he hn
  change (track (tag x) p).2 ∈ valid (track (tag x) p).1 at hp
  change (track (tag y) q).2 ∈ valid (track (tag y) q).1 at hq
  simp only [N.pre_apply,Precision.Seed.restrict,dite_eq_left hp,dite_eq_left hq]
  exact hv ⟨((track (tag x) p).1,p.2.val),hp⟩
    ⟨((track (tag y) q).1,q.2.val),hq⟩ ⟨tracked e h he,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
