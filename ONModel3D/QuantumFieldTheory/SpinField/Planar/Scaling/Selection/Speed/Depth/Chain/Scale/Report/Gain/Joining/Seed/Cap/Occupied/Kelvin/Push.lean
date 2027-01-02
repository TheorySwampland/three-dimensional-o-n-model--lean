module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cylinder

/-! A polynomial magnetic integral on the reflected chart is an ordinary integral with the induced algebra homomorphism on the legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Critical Network
open Finset hiding fold
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Letter.Period.Magnetic.Initial.Window
  (change_scale density integrate fused fold fold_mul fold_eq split)
open Precision.Visit (vacant vacant_integral vacant_value vacant_compact)
open Mobius.Table (monic push push_monic)
open scoped Classical

variable {n k : ℕ} (c : Point 2) (r : Spacing) (Δ : ℝ)
    {H : Mobius.Table → ℝ}

def opposite : Mobius.Table →ₐ[ℝ] Mobius.Table :=
  push (Reverse.reflected c r.val) (fun x => (Reverse.dilation c r.val x)^Δ)

def inverted (b : Block) := b.map (conjugate c r Δ)

def Clear (c : Point 2) (b : Block) : Prop :=
  b.compact ∧ ∀ i, c ∉ tsupport ⇑(b.f i)

theorem Clear.compact {b : Block} (h : Clear c b) : (inverted c r Δ b).compact :=
  fun i => conjugate_compact c r (h.1 i) (h.2 i) Δ

theorem integral_opposite {b : Block} (h : Clear c b)
    (hH : ∀ (a : ℝ) t, H (a • t) = H t * a) :
    integrate (inverted c r Δ b) H = integrate b (H ∘ opposite c r Δ) := by
  change FirstZero.Ball.integrate (fun x => H (monic b.l x)) (conjugate c r Δ ∘ b.f) = _
  rw [integral_conjugate c r Δ _ b.f h.1 h.2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ * _ = H (opposite c r Δ (monic b.l x)) * _
  rw [opposite,push_monic,hH,mul_comm (H _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
