module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Coincide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Covariant

/-! Transport the full contact contraction at one old point. The color removed at the input contributes a sign in both the motor and the edited diagram, so the two signs cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Values amount)
open Acceleration.Support (Fiber Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r δ c : ℝ} {a : Wide}
    {w w' : Flow.Family} {R : Rigid} {γ : Group3}
    {J J' : Site → Values} {V V' : Values} {x : Item}
set_option maxHeartbeats 900000
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {o : F.Tables} {d : ℕ} {M : Motor F T d o} {W : Values}
    (he : G.ends = F.ends) (hs : Contact.Setup G T u)

include hs in
theorem Near.edited (h : Near M W) (hw : Carrier G u r X w) (hw' : Carrier G u r Y w')
    (hn : (nodes w).image R.item = nodes w') (hx : x ∈ points w)
    (hV : Covariant R G u r X Y V V') (j : Fin d) (n : ℕ) :
    (∑ i, factorAt he M W j n x.color i * V (edit G T i n w x)) =
      polarity R.turn.2 w * ∑ i, factorAt he M W j n (R.item x).color i *
        V' (edit G T i n w' (R.item x)) := by
  have hx' : R.item x ∈ points w' := (R.points_image hn) ▸ mem_image_of_mem R.item hx
  let b := x.color
  let s := polarity R.turn.2 w * R.turn.2.sign b
  let A := factorAt he M W j n b
  let B := factorAt he M W j n (R.turn.2.perm b)
  let p := fun i => V (edit G T i n w x)
  let q := fun i => V' (edit G T i n w' (R.item x))
  have h₁ (i k : Contact.End G) (hi : label G i = label G k) : p i = p k :=
    hV.left _ _ (edit_supported hs i n hw hx) (edit_supported hs k n hw hx)
      (equal_edit hs hi _ _ _)
  have h₂ (i k : Contact.End G) (hi : label G i = label G k) : q i = q k :=
    hV.right _ _ (edit_supported hs i n hw' hx') (edit_supported hs k n hw' hx')
      (equal_edit hs hi _ _ _)
  have h₃ (i k : Contact.End G) (hi : turnLabel R.turn (label G i) = label G k) :
      p i = s * multiplier G R.turn i * q k := by
    obtain ⟨_,ht⟩ := hs.ample
    have hv := hV.read _ _ (edit_supported hs i n hw hx) (edit_supported hs k n hw' hx')
      (R.edit_image ht.margins hn hi x n)
    rw [edit_sign R.turn hs hw hx] at hv
    exact hv
  rw [R.color (mem_filter.mp hx).2]
  refine (weighted A (fun i => R.turn.2.sign b * B i) (multiplier G R.turn)
    (fun i => turnLabel R.turn (label G i)) (label G) s p q (multiplier_square G R.turn)
    ?_ ?_ h₂ h₃).trans ?_
  · intro f
    refine (h.factor he R.turn j n b f).trans ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · intro i k hik
    have hi := turnLabel_injective R.turn hik
    rw [equal_multiplier hs.fit hi,h₁ i k hi]
  have hq : (∑ i, R.turn.2.sign b * B i * q i) =
      R.turn.2.sign b * ∑ i, B i * q i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hq]
  change polarity R.turn.2 w * R.turn.2.sign b *
    (R.turn.2.sign b * ∑ i, B i * q i) = _
  rw [mul_assoc,← mul_assoc (R.turn.2.sign b),sign_square,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
