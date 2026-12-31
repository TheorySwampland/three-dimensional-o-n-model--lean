module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation

/-! All period-lattice diagrams are read by the same open word functional as the bounded weighted slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow Network.Flow.Mark
open Network.Flow.Mark.Book (entry key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


open Network.Flow.Slot (shrinkBy)
open Critical (Spacing)

variable {ι : Type} [Fintype ι] {η : Wide} {o : F.Tables}
    {x : (ι → ℝ) → Network.Table.Map F.Tone}
    {t : Trace ι J} {Y : Family → J} {b : Book κ} {D : Module.End J (κ → J)}

omit [Algebra ℝ J] in
theorem similar_move (hs : Similar U) (d : Spacing) (x : Space J) : U (move J d x) = U x := by
  have he : move J d x = affine J (0,d) x := by
    apply token_ext
    intro z
    rw [move_token,affine_token,placeLeg,zero_add]
    rfl
  rw [he,hs]

theorem dilate (h : Fit F) (hs : Similar U) (b : Book κ) (D : Module.End J (κ → J))
    (d : Spacing) {w : Family} (hw : Legal F.protect F.ratio.val w.2) :
    U (b.state U D F (shrinkBy d w)) = U (b.state U D F w) := by
  have hv : Legal F.protect F.ratio.val (shrinkBy d w).2 := (legal_scale d _).mpr hw
  have he := (b.evaluates U D h hw).dilate d (move J d).toMonoidHom
    (b.move_rule U d D (similar_move hs d) F.ratio)
  rw [← he.unique (b.evaluates U D h hv) h.one F.ratio_ge]
  exact similar_move hs d _

theorem from_trace (h : Fit F) (hs : Similar U) (hp : b.Printed U D F Y)
    (hem : ∀ w : Family, w.1 = 0 → Mark.moment U w = 1)
    (hx : AnalyticAt ℝ x 0) (hr : ∀ i, t.take (fun z => x z i) = scaled F Y η.val i) :
    b.Printed U D F (t.diagram o η x) := by
  intro w hw ht
  rw [← hp w hw ht,b.state_eq U D hp hw ht]
  by_cases hn : w.1 = 0
  · have hplain : Plain w := fun i => (Nat.not_lt_zero _ (i.isLt.trans_eq hn)).elim
    rw [diagram_empty hn,b.plain U D h hw hplain]
    exact (hem w hn).symm
  let d := Network.Flow.step F.period F.period_pos (-period F.ratio.val F.period w)
  let v := shrinkBy d w
  have hv : Legal F.protect F.ratio.val v.2 := (legal_scale d _).mpr hw
  have ht' : F.Tuned v := Network.Flow.Slot.tuned_shrink F (p := -period F.ratio.val F.period w) rfl ht
  refine (diagram_nonempty hx hr hn hw ht).trans ?_
  exact (b.state_eq U D hp hv ht').trans (dilate h hs b D d hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
