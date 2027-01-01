module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A stopping cell can require ancestors missing from the finite
working forest. Assign each such cell to a ledger witness of the
same size. The number assigned to each witness is uniformly bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Ancestor

open Shield.Lattice (Mesh Space Archive Folder size size_pos size_strict size_later directory point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap)
open Layer.Issue (source)

variable {T U Y : Type} [Fintype U] [DecidableEq U] [DecidableEq Y]
    {R c p a : ℝ} {K m ℓ n d N k b r₀ : ℕ}
    {G : Shield.Lattice.Mesh T R K} {A : Archive U} {D : Archive Y}
    {F : Folder G A p a} {S I : Finset T} {V : Finset Y}
    {M : Layout T} {L : Experiment.Layout m} {q : T → Spot L n}
    {π₀ : ScaleMap G c r₀} {g : Room q G π₀ M} {E : Epoch L q M N k d}
    {ha : (I : Set T).Pairwise M.apart}


def close (G : Shield.Lattice.Mesh T R K) (D : Archive Y) (m d : ℕ) (V : Finset Y) (i : T) :=
  V.filter fun y => G.side i ≤ D.side y * (width m:ℝ)^d ∧ D.side y ≤ G.side i ∧
    dist (G.center i) (D.center y) ≤ 2 * G.width i + D.side y

def bundle (R : ℝ) (A : Archive U) (D : Archive Y) (V : Finset Y) (u : U) :=
  V.filter fun y => D.side y = A.side u ∧
    dist (A.center u) (D.center y) ≤ 2*(R*A.side u) + 2*A.side u

def volume (R : ℝ) := Archive.fee R⁻¹ 256

omit [DecidableEq Y] in
theorem close_bound (i : T) : (close G D m d V i).card ≤ slots m d R := by
  have hR := zero_lt_one.trans_le G.large
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  refine D.bound (z := G.center i) (by positivity) le_rfl (G.width_pos i) _ ?_
  intro x hx
  obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hx).2
  have hu : G.side i ≤ G.width i := le_mul_of_one_le_left (G.positive i).le G.large
  refine ⟨?_,hb.trans (hu.trans (le_mul_of_one_le_left (G.width_pos i).le (by norm_num))),?_⟩
  · rw [inv_mul_le_iff₀ (by positivity),mul_assoc,mul_comm ((width m:ℝ)^d)]
    exact mul_le_mul_of_nonneg_left ha hR.le
  linarith only [hc,G.width_pos i]

omit [Fintype U] [DecidableEq U] [DecidableEq Y] in
theorem bundle_bound (hR : 1 ≤ R) (u : U) :
    (bundle R A D V u).card ≤ volume R := by
  have hr := zero_lt_one.trans_le hR
  have hs := A.positive u
  have ht := le_mul_of_one_le_left hs.le hR
  refine D.bound (z := A.center u) (inv_pos.mpr hr) le_rfl (mul_pos hr hs) _ ?_
  intro y hy
  obtain ⟨he,hx⟩ := (mem_filter.mp hy).2
  rw [he,inv_mul_cancel_left₀ hr.ne']
  exact ⟨le_rfl,by linarith only [ht,hs],by linarith only [ht,hs,hx]⟩

def Charged (F : Folder G A p a) (D : Archive Y) (m d b : ℕ)
    (I : Finset T) (V : Finset Y) :=
  ∀ y ∈ V, (∃ i ∈ I, y ∈ close G D m d V i) ∨
    ∃ u ∈ (F.stamp b).book G.balls I, y ∈ bundle R A D V u

theorem charge (h : Charged F D m d b I V) :
    V.card ≤ I.card * slots m d R + ((F.stamp b).book G.balls I).card * volume R := by
  let W := (F.stamp b).book G.balls I
  have hs : V ⊆ I.biUnion (close G D m d V) ∪ W.biUnion (bundle R A D V) :=
    fun y hy => mem_union.mpr ((h y hy).imp mem_biUnion.mpr mem_biUnion.mpr)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_biUnion_le.trans ((sum_le_sum (fun i _ => close_bound i)).trans_eq
      (by rw [sum_const,smul_eq_mul]))
  exact card_biUnion_le.trans ((sum_le_sum (fun u _ => bundle_bound G.large u)).trans_eq
    (by rw [sum_const,smul_eq_mul]))

end Physical.Ancestor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
