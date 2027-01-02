module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Rear
import Mathlib.Tactic.Linarith

/-! The canonical and exactly rotated rear lists use a common
prediction at the preceding time. Neither list changes the center,
including at a reflection with a nonintegral lattice coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Reference TreeJet WordJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {m j k n : ℕ} {Q : Model (↥S → A)} {U : Set Site}
    {K : Channel (width m) A} {p : Rate k} {F G : (↥S → A) → Direction}

open Reconcile.Shift (Scene Parent Calibrated rings direct previous word)
open Survey (extentBox)
open TreeJet.Layout (diameter outer)

variable [Nonempty A] {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {s n₀ P : ℕ} {ρ : Spacing}
    {u v : ι → Signal.Mark} {hc : Meet.Mixing.Interior K}
    {E : ℤ → Expansion ℕ A X} {hb : Baseline E s (-(j:ℤ))}
    {lab : Fin 2 → A → ℝ} {x : X}
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Network.Flow.Mark.Group (pattern)
open Relay.Positive (inner)
open Relay.Layout (Zone)
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

variable {N : ℕ} {R τ r ρ₀ : Spacing}

omit [Nonempty A] in
theorem moved (h : Zone m N j 0 R ρ₀ τ r) (hρ : 64*ρ.val ≤ R.val)
    (hp : Calibrated (j := j) hc hb lab x p n₀ P (inner ρ)) (a : Group3) (w : Network.Mobius.Table.Outside)
    (hD : Shift.Margin m j n₀ ρ (leg τ r (pattern a (Network.Flow.Pattern.inverted w))))
    (hn : w.val.length ≤ j) :
    let t := Network.Flow.Pattern.inverted w
    let u := Cubic.turnMark a ∘ leg τ r t
    let v := leg τ r (pattern a t)
    ∃ hu hv W,
      Nonempty (Forecast K (table hb (box (extentBox m j)) x) (boundary m N j R r) p t.size j
        (word lab E s j x u hu) W) ∧
      Nonempty (Forecast K (table hb (box (extentBox m j)) x) (boundary m N j R r) p t.size j
        (word lab E s j x v hv) W) := by
  intro t u v
  have he (i) : (v i).2 = (u i).2 ∧ ‖(v i).1-(u i).1‖ ≤ 1 := displacement a τ r t i
  have hu := close_scene hD he
  have hv := close_scene (v := v) hD (fun _ => ⟨rfl,by rw [sub_self,norm_zero]; exact zero_le_one⟩)
  have hx (i : Fin t.size) : 1 < radius ((pattern a t).point i) := by
    change 1 < radius (point_linear a.1 (t.point i))
    rw [Cube.radius_spin]
    exact (by norm_num : (1:ℝ) < 2).trans (Network.Flow.Pattern.inverted_high w i).1
  have hr : (inner ρ).val ≤ R.val := by
    have hs : 16*(inner ρ).val ≤ ρ.val := Relay.Positive.inner_le ρ
    have hpos : 0 < ρ.val := ρ.property
    linarith only [hρ,hpos,hs]
  have h₁ := clear (a := pattern a t) h hu hr id hx (fun i => (he i).1.symm) (fun i => (he i).2)
  have h₂ := clear (a := pattern a t) h hv hr id hx (fun _ => rfl)
    (fun i => by change ‖(v i).1-(v i).1‖ ≤ 1; rw [sub_self,norm_zero]; exact zero_le_one)
  have h₃ (i) : Shift.Near m (u i) (v i) := by
    apply Shift.Near.symm
    have hw : (1:ℝ) ≤ width m := Nat.one_le_cast.mpr (width_pos m)
    exact ⟨(he i).1,(he i).2.trans (by linarith only [hw])⟩
  obtain ⟨W,hW,hW'⟩ := adjacent hp hu hv h₁ h₂ ((Fintype.card_fin _).trans_le hn) h₃
  rw [Fintype.card_fin] at hW hW'
  exact ⟨_,_,W,hW,hW'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
