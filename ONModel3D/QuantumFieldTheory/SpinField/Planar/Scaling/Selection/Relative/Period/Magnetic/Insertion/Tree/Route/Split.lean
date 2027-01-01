module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Cut

/-! Cut a packet at its distinguished sphere. Either residual packet is the identity when that part of the original chain is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route

open Finset
open scoped Classical
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Network.Flow (Sphere Item Family Within)
open Network.Flow.Mark (Leg)
open Network.Flow.Mark.Book (sphere)
open Network.Flow.Room (Ratio Inside Outside Encloses)

variable {E J κ : Type} [CommRing E] [CommRing J] [Module J E] [Fintype κ]
    {A : ℝ} {B : Spacing} {q g : Sphere} {k : Bool} {i : Item}
    {n m : ℕ} {O : Family} {a : Fin O.1}
    (t : Sphere → Template E J κ) (ℓ : Leg → E) (y : Point 2)

open Network.Flow (lowItem highItem lowSet highSet)
open Network.Flow.Room (Cut MarkAt low_mem_iff high_mem_iff cuts)
variable {a₀ : Spacing}

local notation "R" => rule t ℓ B y

theorem below_eq (hr : Ratio A B.val) (hn : n ≤ m) (hg : g.2.val = a₀.val * B.val^n)
    (x : (Branch E Sphere)) :
    belowChain R B.val g (.inr (g.1,a₀,m)) x = packet t B y (g.1,a₀) x n := by
  rw [belowChain]
  by_cases h : 0 < n
  · rw [ite_eq_left ((low_mem_iff hr hg).mpr h)]
    simp only [lowItem,Sum.map_inr,ite_true,(cuts hr hn hg).1,rule,Nat.sub_add_cancel h]
  rw [ite_eq_right (mt (low_mem_iff hr hg).mp h)]
  rw [Nat.eq_zero_of_not_pos h]
  rfl

theorem above_eq (hr : Ratio A B.val) (hn : n ≤ m) (hg : g.2.val = a₀.val * B.val^n)
    (x : (Branch E Sphere)) :
    aboveChain R B.val B.property g (.inr (g.1,a₀,m)) x =
      packet t B y (sphere B (g.1,a₀) (n+1)) x (m-n) := by
  rw [aboveChain]
  by_cases h : n < m
  · rw [ite_eq_left ((high_mem_iff hr hg).mpr h)]
    simp only [highItem,Sum.map_inr,ite_true,(cuts hr hn hg).2,rule,
      show m-(n+1)+1 = m-n by omega]
    rfl
  rw [ite_eq_right (mt (high_mem_iff hr hg).mp h),Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  rfl

theorem mark_split (hr : Ratio A B.val) (hm : MarkAt B.val g n i) (x : (Branch E Sphere)) :
    R i x = aboveChain R B.val B.property g i
      ((t g).wall.pass (hit y g) g (belowChain R B.val g i x)) := by
  obtain ⟨d,m,rfl,hn,hg⟩ := hm
  have hs : sphere B (g.1,d) n = g := Prod.ext rfl (Subtype.ext hg.symm)
  rw [rule,below_eq t ℓ y hr hn hg,above_eq t ℓ y hr hn hg]
  have hp := packet_add t y B (g.1,d) x (n+1) (m-n)
  rw [show n+1+(m-n) = m+1 by omega] at hp
  rw [hp,packet,hs]

theorem decompose (h : Cut A B.val O g n a) (x : (Branch E Sphere)) :
    R (O.2 a) x = aboveChain R B.val B.property g (O.2 a)
      ((t g).wall.pass (hit y g) g (belowChain R B.val g (O.2 a) x)) :=
  mark_split t ℓ y h.ratio h.mark x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route
end
