module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Read

/-! Read the magnetic remainder and both components of the first level on
one and the same stationary field, at either admissible width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Letter.Period.Magnetic.Recovery (reprice)
open Letter.Period.Magnetic.Report (colors colors_apply)
open Joint.Change (exterior)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val)
    (hθ : θ.val ≤ 1/10) (g : High.Supply.Gap σ Q Δ d)

local notation "R" => reprice (F := X.F) (le_refl u) hw
local notation "Y" => X.atWidth θ hθ

set_option maxHeartbeats 1000000 in
theorem remainder (n : ℕ) (x : Mass X.F u) :
    X.remainder g n X.base (R x) = R ((Y).remainder g n (Y).base x) := by
  change High.residual (X.magnetic g.room) X.c X.m.a (High.table X.m.a X.o η X.base)
    (exterior X.F X.h X.o X.base) n _ = _
  rw [table X (θ := θ)]
  exact residual hw (X.magnetic g.room) ((Y).magnetic g.room) X.c X.m.a _
    (outer X hw hθ) x n

set_option maxHeartbeats 1000000 in
theorem first (k : ℕ) (I : Fin 2 → Mass X.F u) :
    X.first g k X.base (R ∘ I) = (Y).first g k (Y).base I := by
  erw [High.Supply.first,High.Supply.first,_root_.smul_apply,_root_.smul_apply,
    _root_.sum_apply,_root_.sum_apply,X.gauge.initial,(Y).gauge.initial]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => ?_)
  change X.h.probe X.o k i X.base (R (I i) - X.remainder g 0 X.base (R (I i))) =
    (Y).h.probe X.o k i (Y).base (I i - (show Mass X.F u from (Y).remainder g 0 (Y).base (I i)))
  erw [remainder X hw hθ,← map_sub]
  exact observe X hw hθ (Slot.Room.far X.F k i) _

theorem scalar (sp : Spectrum Q Δ) (k : ℕ) {A : Type} [Fintype A]
    (mark : Fin 2 → A → ℝ) (U : A → Mass X.F u) :
    (X.replacement g sp k).scalar mark X.base (R ∘ U) =
      ((Y).replacement g sp k).scalar mark (Y).base U := by
  have he : colors mark (R ∘ U) = R ∘ colors mark U := by
    funext i
    simp only [colors_apply,Function.comp_apply,map_sum,map_smul]
  change X.first g k X.base (colors mark (R ∘ U)) = _
  rw [he,first X hw hθ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
