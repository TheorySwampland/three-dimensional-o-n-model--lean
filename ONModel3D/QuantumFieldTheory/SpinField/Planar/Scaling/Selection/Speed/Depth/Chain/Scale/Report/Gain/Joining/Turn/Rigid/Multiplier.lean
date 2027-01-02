module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pattern

/-! A contact records the sign of its output endpoint while removing exactly one old magnetic colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Network.Flow.Room (tag socket)
open Acceleration.Start
open Contact (End move sign coefficient)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Mark.Tree (nodes_join)
open Recovery.Letter.Restart.Symmetry (site)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
variable {G : Frame κ} {T : Tuning κ} {o : F.Tables} {ℓ : ℕ}
    {g : Group3} {x : Item} {i j : Contact.End G}
set_option maxHeartbeats 1200000
open Room (Margins bottom)
open Acceleration.Support (Carrier)
variable {X Y : Finset Site} {u r : ℝ}

theorem segment_sign (g : Group3) (G : Frame κ) (T : Tuning κ)
    (i : Contact.End G) (q : Flow.Sphere) (n : ℕ) :
    polarity g.2 (Contact.segment G T i q n) = multiplier G g i := by
  rw [Contact.segment,polarity_join,ring_sign,one_mul]
  cases i with
  | inl c =>
    change (∏ _ : Fin 1, g.2.sign c) = g.2.sign c
    simp
  | inr i =>
    rw [Contact.endWord,pattern_sign]
    rfl

theorem edit_sign (g : Group3) (hs : Contact.Setup G T u)
    (hw : Carrier G u r X w) (hx : x ∈ points w)
    (i : Contact.End G) (n : ℕ) :
    polarity g.2 (edit G T i n w x) =
      polarity g.2 w * g.2.sign x.color * multiplier G g i := by
  obtain ⟨_,ht⟩ := hs.ample
  rw [edit,Contact.output_eq ht.margins,polarity_join,segment_sign,
    ← sign_tail g hs.fit hw.1 hx,mul_assoc _ (g.2.sign x.color) (g.2.sign x.color),
    sign_square,mul_one]
  rfl

theorem turnLabel_injective (g : Group3) : Function.Injective (turnLabel g) := by
  intro i j h
  cases i <;> cases j <;> simp only [turnLabel,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at h ⊢
  · exact g.2.perm.injective h
  exact unturn g h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
