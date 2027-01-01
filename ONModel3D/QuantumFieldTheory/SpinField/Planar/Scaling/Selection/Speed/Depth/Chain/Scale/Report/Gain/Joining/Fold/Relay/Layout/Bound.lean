module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Precision

/-! The actual menus carry the signed variation and length allowances
of the original setting. Their scalar and formal uses agree to the
chosen common precision before summing over the inverse slots. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet MeasureTheory
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {m N j B n i k : ℕ}
    {R ρ r : Spacing} {ε a D A₀ C₀ q : ℝ} {G : Arm.Rate}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    {f : Readout A Direction m N j ρ} {g : Readout A ℝ m N j ρ}
    (u : Setting ν b D A₀ C₀ q G)

local notation "v" => level F.ratio r i
local notation "χ" => precision u

theorem column (he : Leg p b.unit v f g D χ k a) (z : κ) :
    (h.inside hi f g z).Bound k a (χ*(8*D+1)*u.cap) u.cap u.H := by
  obtain ⟨hl,ht⟩ := length_front u.budget z
  have hu (w : (b.inner z).support) :=
    he.product u.height (precision_pos u).le w.val.val w.val.val.point
      (fun t => (w.val.property t).2.le.trans (b.small.trans (by norm_num))) (hl w)
  exact ⟨ht,u.tuning.cap,fun w y => (hu w y).1,fun w y => (hu w y).2.1,
    fun w y => (hu w y).2.2⟩

theorem row (he : Leg p b.unit v f g D χ k a) (z : κ) :
    (h.outside hi f g z).Bound k a (χ*(8*D+1)*u.cap) u.cap u.H := by
  obtain ⟨hl,ht⟩ := length_rear u.budget z
  have hu (w : (b.outer z).support) :=
    he.product u.height (precision_pos u).le w.val.val w.val.val.outer
      (fun t => (Flow.Pattern.inverted_high w.val t).2.le) (hl w)
  exact ⟨ht,u.tuning.cap,fun w y => (hu w y).1,fun w y => (hu w y).2.1,
    fun w y => (hu w y).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
