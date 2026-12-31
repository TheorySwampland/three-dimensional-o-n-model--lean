module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked

/-! Read a common shrink of an atomic insertion with no new marks. The exterior socket is the same as that used by the observation loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Slot

variable {κ ι J : Type} [Fintype ι] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {x : (ι → ℝ) → Table.Map F.Tone}

def Atom.shrunken (a : Atom ι F u) (o : F.Tables) (η : Wide)
    (x : (ι → ℝ) → Table.Map F.Tone) (O : Family) (n : ℕ) (z : ι → ℝ) : ℝ :=
  ∑ i, a.weight i z * datum o η x
    (join O (shrinkBy (Slot.scale F n) (a.label i).val)) z

namespace Book

theorem valid_shrink (h : Room F u η γ) {w : Family} (hw : ValidLocal F u w) (n : ℕ) :
    ValidLocal F u (shrinkBy (Slot.scale F n) w) := by
  refine ⟨(legal_scale _ _).mpr hw.1,tuned_shrink F (scale_lattice F n) hw.2.1,fun i => ?_⟩
  let a := Slot.scale F n
  change ‖(Item.scale a (w.2 i)).center‖ + F.protect * (Item.scale a (w.2 i)).last F.ratio.val < u
  rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg a.property.le,
    mul_left_comm F.protect,← mul_add]
  have hu : 0 ≤ u := le_trans (by norm_num) h.lower
  exact (mul_lt_mul_of_pos_left (hw.2.2 i) a.property).trans_le
    (mul_le_of_le_one_left hu (scale_le_one F n))

variable [Fintype κ] {b : Book κ} {L V : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {r : J} {O : Family} {o : F.Tables} {t : Trace ι J}

theorem read_shrink (h : Room F u η γ) (hc : Dilates (moment L) F.ratio r)
    (hr : b.Printed L D F (t.diagram o η x)) (hO : Remote F O)
    (hv : b.Socket L D (F := F) O V) (hx : AnalyticAt ℝ x 0)
    (a : Atom ι F u) (n : ℕ) :
    t.take (a.shrunken o η x O n) =
      V ((radial J F.ratio^n) (a.openState t (b.localState L D F u))) := by
  let w (i) := shrinkBy (Slot.scale F n) (a.label i).val
  have hf (i) := datum_analytic o η hx (join O (w i))
  unfold Atom.shrunken
  rw [t.sum (f := fun i z => a.weight i z * datum o η x (join O (w i)) z)
    (fun i => (a.analytic i).mul (hf i)),Atom.openState,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [t.mul (a.analytic i) (hf i),map_smul,map_smul,smul_eq_mul]
  have hw := valid_shrink h (a.label i).property n
  have he := b.state_eq L D hr (hO.join h.fit h.upper hw) (tuned_join F hO.tuned hw.2.1)
  rw [b.socket_read L D h.fit h.upper hO hw hv] at he
  have hs := b.shrink D h.fit hc (a.label i).property.1 n
  rw [← scale_lens] at hs
  rw [hs] at he
  exact congrArg (t.take (a.weight i) * ·) he

end Book

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
