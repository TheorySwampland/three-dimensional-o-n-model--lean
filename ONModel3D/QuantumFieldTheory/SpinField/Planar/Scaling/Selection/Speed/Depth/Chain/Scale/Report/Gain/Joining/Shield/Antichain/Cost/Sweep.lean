module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Size

/-! An attached expansion can be traversed one edge at a time. The number of paid edges is bounded by the sum of the original support sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Acceleration.Register (lattice Geometry Packet size)
open Precision.Count (Connected)
open Turn.Draw (Marked output title attached)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ}
    {M V U X Y Z Q : Finset Site} {S : Finset (Finset Site)} {p : Marked}
    {x y z : Site}

set_option maxHeartbeats 800000

theorem Linked.erase (h : Linked H M V) (x : Site) :
    Linked H (insert x M) (V.erase x) := by
  intro U hu hn
  obtain ⟨a,ha,b,hb,he⟩ := h U (hu.trans (erase_subset _ _)) hn
  refine ⟨a,ha,b,?_,he⟩
  rcases mem_union.mp hb with hb|hb
  · exact mem_union_left _ (mem_insert_of_mem hb)
  by_cases he : b = x
  · exact mem_union_left _ (mem_insert.mpr (.inl he))
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨he,(mem_sdiff.mp hb).1⟩,(mem_sdiff.mp hb).2⟩)

theorem Linked.sweep (h : Linked H M V) (f : Finset Site → ℝ) {b : ℝ}
    (hf : ∀ (U : Finset Site) (x y : Site), y ∈ U → ‖x-y‖ ≤ H →
      f (insert x U) ≤ f U + b) :
    f (M ∪ V) ≤ f M + V.card * b := by
  induction V using Finset.strongInductionOn generalizing M with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨x,hx,y,hy,he⟩ := h V Subset.rfl hn
    simp at hy
    have hh := ih _ (erase_ssubset hx) (h.erase x)
    rw [show insert x M ∪ V.erase x = M ∪ V by
      rw [insert_union,← union_insert,insert_erase hx]] at hh
    refine hh.trans ((add_le_add_left (hf M x y hy he) _).trans_eq ?_)
    have hcard : (V.card:ℝ) = 1 + (V.erase x).card := by
      rw [add_comm]
      exact_mod_cast (card_erase_add_one hx).symm
    rw [add_assoc,hcard,add_mul,one_mul]

theorem output_bound (g : Geometry m H r u δ) (hD : Packet H p.1) :
    (output m p.2).card ≤ size p.1 := by
  have hh := Turn.Draw.output_card p.2 hD g.positive.le g.wide
  have hc : p.1.card ≤ size p.1 := by
    simpa [size] using
      (sum_le_sum (s := p.1) (f := fun _ => (1:ℕ)) (g := Finset.card)
        fun X hX => card_pos.mpr (hD.connected X hX).1)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
