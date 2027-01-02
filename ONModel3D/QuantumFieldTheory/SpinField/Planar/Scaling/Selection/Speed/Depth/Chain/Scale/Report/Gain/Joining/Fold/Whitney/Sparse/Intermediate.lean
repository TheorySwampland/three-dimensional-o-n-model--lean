module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Error

/-! Compare a signed joint density with its old signed row followed by a common positive conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Finset WordJet
open Magnetic.Word.Switch (Record error loss Bound)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}
open Magnetic.Word.Switch (replacement pushed)
variable {p q q' : Record Y I J} {f f' : Y × I × J → ℝ}
    {b b' : Y → ℝ} {c c' : Y × I → ℝ} {a a' : Y × J → ℝ}

set_option maxHeartbeats 900000 in
theorem intermediate (ht : 1 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : Shield.mix univ q.full Prod.fst Ring.swap δ)
    (h : Switch.Bound q f b c a d K δ)
    (he : Switch.error p.fresh q.fresh c ≤ 3*δ)
    (hb : Switch.error p.base q.base b ≤ 3*δ) :
    gap (mass q.full f) (joined p q a) ≤ 3*(24*(T*δ+T⁻¹*K)) := by
  have ht' := zero_lt_one.trans_le ht
  have hw : δ ≤ 3*δ := by linarith
  have hi := Switch.replacement (a := fun x => a (x.1,x.2.2)) (b := fun x => b x.1)
    (c := fun x => c (x.1,x.2.1)) (d := d)
    ht' q.nonneg (q.adjoin_nonneg q) (q.adjoin_nonneg p) (h.determinant.trans hw)
    ((q.separation hq).trans hw) ((Switch.Record.local_error p q b c).trans (add_le_add he hb))
    h.full (Switch.pushed q.push_past h.past_four) (Switch.pushed (Switch.Record.keep q q) h.past_four)
    (Switch.pushed (Switch.Record.keep p q) h.past) (Switch.pushed (Switch.Record.keep p q) h.past_four)
    (Switch.pushed q.push_fresh h.fresh_four) (Switch.pushed q.restore h.fresh) (Switch.pushed q.restore h.fresh_four)
    (Switch.pushed (o := Prod.fst) (Switch.Record.keep_base p q) h.base)
    ((q.push_base (fun y => loss d (b y)^2)).trans_le (h.rare.trans hw))
    ((Switch.Record.keep_base p q (fun y => loss d (b y)^2)).trans_le (h.rare.trans hw))
  refine hi.trans ?_
  linarith only [le_mul_of_one_le_left hδ.le ht,hδ,mul_nonneg (inv_pos.mpr ht').le hK]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
