module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram

/-! At a measured sphere the two template menus give the true local pairing, hence their formal inverse gives the same gain on each calibrated state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment

open Network Network.Flow Network.Flow.Mark TreeJet Finset
open WordJet (Direction)
open Critical (Spacing)
open scoped Classical

variable {Ω : Type} {ok : Leg → Prop} {V : Leg → Ω → Direction} {P : ℕ}
    {x y : Space Direction} {f g : Ω → Direction}
    {L : Space Direction →ₗ[Direction] Direction}

variable [Fintype Ω] {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : Relay.System Ω κ} {b : Book κ} {i n : ℕ} {q : Sphere} {B : Spacing}

structure Wall (ok : Leg → Prop) (V : Leg → Ω → Direction) (P : ℕ) (b : Book κ)
    (S : Relay.System Ω κ) (q : Sphere) (i : ℕ) : Prop where
  front : ∀ a, Matches ok V P (b.front Direction q a) (S.inside i a)
  rear : ∀ a, Matches ok V P (b.rear Direction q a) (S.outside i a)
  inverse : ∀ a c, S.inverse i a c = Arm.inverse (Matrix.of fun j k =>
    S.law.law (S.outside i j * S.inside i k)) a c

theorem Wall.dual (hw : Wall ok V P b S q i) (h : Exact ok V (P+P) S.law L) (a c : κ) :
    Dynamic.dual b L q a c = S.inverse i a c := by
  have he : Dynamic.pairing b L q =
      Matrix.of fun j k => S.law.law (S.outside i j * S.inside i k) :=
    Matrix.ext fun j k => h.pair (hw.rear j) (hw.front k)
  rw [Dynamic.dual,he,hw.inverse]

theorem Wall.erase (hw : Wall ok V P b S q i) (h : Exact ok V (P+P) S.law L)
    (hx : Matches ok V P x f) :
    Matches ok V P (Dynamic.erase b L (Dynamic.dual b L) q x) (S.step i f) := by
  have he (a : κ) : (∑ c, Dynamic.dual b L q a c * L (b.rear Direction q c * x)) =
      S.gain i a f := by
    rw [S.gain_apply]
    exact sum_congr rfl fun c _ => congrArg₂ (· * ·) (hw.dual h a c) (h.pair (hw.rear c) hx)
  rw [Dynamic.erase,S.step_apply]
  refine hx.sub (total fun a => ?_)
  rw [he]
  exact (hw.front a).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment
end
