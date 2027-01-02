module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Comparison

/-! Transport the low column prices from the magnetic axis to every live stop on the chosen high table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Lag.Axis (scale)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j d N B m k i n : ℕ} {v : ℤ}


variable (u : Segment F d j J k v)

open WordJet

variable {X : Type} [NormedAddCommGroup X] {x y : X} {b : Book κ}
    {E : ℕ → ℕ → List Signal.Mark → X → X → Direction} {s o : ℕ} {σ : ℝ}

def Columns (F : Flow.Frame κ) (b : Book κ)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    (d s j J o : ℕ) (σ : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    ∀ i n, Lag.Band.Cut F d J i n → ∀ q : Fin (n+1), ∀ z h, h ≤ o →
      |Lag.Axis.observable b E s j (scale F (Lag.Band.rung F i n q) J) z x y h| ≤ exp (σ*j)

theorem Segment.columns (hp : Columns F b E d s j J o σ)
    (hσ : 0 < σ) (hj : j ≤ J) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ t ≤ u.n, ∀ z h, h ≤ o →
      |Lag.Axis.observable b E s j (Layout.level F.ratio u.entrance t) z x y h| ≤ exp (σ*J) := by
  refine u.field (fun r z h => Lag.Axis.observable b E s j r z x y h) _ ?_
  intro q z h hh
  exact (hp x hx y hy _ _ u.cut q z h hh).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hσ.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
