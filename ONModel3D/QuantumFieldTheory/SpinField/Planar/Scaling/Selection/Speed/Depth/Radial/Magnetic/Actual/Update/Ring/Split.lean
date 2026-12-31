module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring

/-! Every nonempty set of deletions isolates one common inner
problem, on two nested panels of the same moving law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open scoped Classical

variable {A U Z : Type} [Fintype A] [Fintype U] {m N r d s k : ℕ} {P : Precision}
    {b : Word A m × U → Z} {p : Law (Word (Word A m × U) N)}
    {q : Law (Word (Word A m × U) s)} {g : Word (Word A m × U) s → ℝ}

def Shields (P : Precision) (b : Word A m × U → Z)
    (p : Law (Word (Word A m × U) N)) (d k r : ℕ) : Prop :=
  ∀ i : Fin (d+1), ∀ h : box (7*radius r i.val) ⊆ box N,
    Shield p b (2*radius r i.val) h (P.E^(2^d*k))

omit [Fintype A] [Fintype U] in
theorem extract_read (h : s ≤ N) {a : ℕ}
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box a) g) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box a) (g ∘ extract h) :=
  fun _ _ he => hg _ _ fun i hi => he ⟨i.val,box_subset h i.property⟩ hi

omit [Fintype A] [Fintype U] in
theorem inner_sees (b : Word A m × U → Z) (h : s ≤ N) {a : ℕ} (ha : a ≤ s) :
    Sees (terminal b ∘ extract h) (innerOutput b (box_subset (ha.trans h))) := by
  intro x y he
  exact congrArg (extract ha) he

omit [Fintype A] [Fintype U] in
theorem terminal_sees (b : Word A m × U → Z) (h : s ≤ N) :
    Sees (terminal b) (terminal b ∘ extract h) :=
  fun _ _ he => congrArg (extract h) he

theorem split_ring (H : Layers A) (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m))
    (hp : Shields P b p d k r) (hq : Shields P b q d k r)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Fibre.Split P b (extract h) p q d k g (panel P H r R) (panel P H r R) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,hl,ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hs
  have ha : 0 < a := by unfold a; omega
  have hk : Within P (combine s m) := hN.lower (combine_mono _ h)
  have hb : r ≤ combine s m := (show r ≤ s by omega).trans (le_combine _ _)
  have he := hp i (box_subset (hl.trans h))
  have hd : Shield q b (2*a) (box_subset hl) (P.E^k) := by
    intro F hF he
    obtain ⟨G,hG⟩ := hq i (box_subset hl) F hF he
    exact ⟨G,fun H hH hH' => (hG H hH hH').trans (pow_le_pow_of_le_one
      P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  have hgr : ReadsOn (fun j : ↥(box s) => j.val ∈ box (2*a)) g :=
    fun x y e => hg x y fun j hj => e j (box_subset (by unfold a; omega) hj)
  refine ⟨2*a,7*a,_,_,inner P H R r a,outer P H R r a,outer P H R r a,he,hd,
    inner_sees b h hl,?_,split P H R ha ht,?_,?_,?_,?_,inside_read P H R har,
    extract_read h hgr,hgr,outside_read P H R b hi har,outside_read P H R b hi har⟩
  · rw [split P H R ha (ht.trans h),inside_project P H R h (by unfold a; omega : a+r ≤ s)]
  · intro x
    exact (bounded hk hb H R (box_subset (inside m ha ht)) x).trans (P.pow_mono (by decide))
  · intro x
    exact (bounded hN (hb.trans (combine_mono _ h)) H R sdiff_subset x).trans
      (P.pow_mono (by decide))
  · intro x
    exact (bounded hk hb H R sdiff_subset x).trans (P.pow_mono (by decide))
  exact extract_read h (inside_read P H R har)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
