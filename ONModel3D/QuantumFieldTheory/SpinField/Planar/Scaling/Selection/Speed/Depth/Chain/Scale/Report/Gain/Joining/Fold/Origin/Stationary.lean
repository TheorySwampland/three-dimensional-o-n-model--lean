module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection

/-! A normalized stationary word with its genuine centered covariance converges to the cubic row of the same template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud snap origin snap_origin region)
open Selection.Return.Local
open LocalTest (regular)
open Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Recovery.Letter
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)

local notation "b" => (width m:ℝ)
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

open Letter.Period.Magnetic.Short.Free (Fields)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Magnetic.Short.Spin (label)
open Smooth (kernel)
open Meet.Mixing (mean)

variable {α : ℝ} (W : Fields a α) (hW : W.seed = Seed.physical v h hp) (hα : Δ < α)

open Letter.Period (Neutral)
open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic

variable (w : Neutral s)
    (M : ℕ)

local notation "ρ" => residue a.drift M a.experiment.zero

open Network

open scoped Matrix

variable {O : Flow.Family} (ho : Flow.Mark.Exterior O)

local notation "D" => stencil O


def Small (v : Model Q Δ m (A × Tag.Bits)) (X : regular v.fixed) : Prop :=
  ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
    ‖X.val - (Hilbert.sample v.q (model_positive v)).localize (box n) X.val‖ ≤
      C*Real.exp (-(d*(n+1:ℕ)))

def reading (v : Model Q Δ m (A × Tag.Bits)) (X : regular v.fixed)
    (j : ℕ) (t : List Signal.Mark) :=
  Lag.covariance (Seed.mark v) j t v.q
    (Potential.Center.observe (model_positive v) (j^2) X.val) * Lag.units (Seed.mark v) t v.q

include hW hα ho

theorem stationary (y : Fin r → ℝ) (hy : Small v (s.potential y)) :
    Tendsto (fun n => (b^(3:ℝ))^n * reading v (s.potential y) n ((D).order m n))
      atTop (𝓝 (Short.Cubic.row M W ρ O ⬝ᵥ (Short.Cubic.embedding M W ρ w *ᵥ y))) := by
  obtain ⟨z,⟨π⟩⟩ := resolution s (W.spectrum.outside.low le_rfl)
    (W.spectrum.inside.low le_rfl) 3 le_rfl
  have ht := (truncated h hp W hW hα π w D (injective ho) M y hy).mul
    (units h hp W hW hα D)
  rw [row W π w M ho y] at ht
  refine ht.congr fun n => ?_
  have hb := zero_lt_one.trans (Smooth.base_one v)
  have he := pow_ne_zero n (pow_ne_zero O.1 (Real.rpow_pos_of_pos hb Δ).ne')
  have hprod (a z c d : ℝ) (hz : z ≠ 0) : (a*z*c)*(z⁻¹*d) = a*(c*d) := by
    rw [mul_right_comm a z c,mul_assoc (a*c) z,← mul_assoc z,mul_inv_cancel₀ hz,one_mul,mul_assoc]
  rw [mul_pow,reading]
  exact hprod _ _ _ _ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
