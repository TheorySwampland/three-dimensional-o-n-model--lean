module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the accumulated scalar against the centered insertion before allowing any error in either prediction. Then cut the two terminal boxes simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j C k : ℕ} {c : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

variable [Nonempty A]
    {hν : IsFreeBoundaryState betaChi ν}
    {Q : Model (↥(domain m (C*j)) → A)}
    {X F : (↥(domain m (C*j)) → A) → Direction}
    {G H M B D W ε R : ℝ} {n₀ : ℕ}

theorem neutral {Ω : Type} [Fintype Ω] (Q : Model Ω) (X F : Ω → Direction) (v : Direction) :
    Q.law ((X - fun _ => v) * Relay.center Q F) = Q.law (X * Relay.center Q F) := by
  have hv : (fun _ : Ω => v) * Relay.center Q F = fun z => Relay.center Q F z * v :=
    funext fun _ => mul_comm _ _
  rw [sub_mul,Relay.Truncate.subtract,hv,Q.law_mul,Relay.center_vacuum,zero_mul,sub_zero]

attribute [local instance] Relay.Panel.finite

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
omit [Nonempty A] in
theorem together {L e : ℕ} {P : Sensor A 0 L}
    (hp : Density.Pairing.Settled ν hc C N j k ε H M Q)
    (hQ : Measured P ν Q) (hc' : 0 < ‖c‖) (he : 8*(e:ℝ) ≤ ‖c‖)
    (v : Placed m N (C*j) e c)
    {g : Entry.Output A (TreeJet.Layout.report m ((C*j)^N) e c) → Direction}
    (hZ : Prediction Q k 1 ↑(TreeJet.Layout.outer m ((C*j)^N) e c) (v.sample hc)
      (Relay.center Q F) g (exp (H*j)) (exp (-(M+2*H+2)*j)))
    (hm : ((v.sample hc).reference P (center 0 L c) (width L*e) (width L*e)).mass k 1 g ≤
      exp (ε*j) * (‖c‖^3)⁻¹)
    (hX : Gap.Reaches hc P Q N k 0 ‖c‖ (exp (B*j)) (exp (-(M+2*H+2)*j)) W X)
    (hB : B ≤ H) :
    testNorm k 1 (Q.law (X * Relay.center Q F)) ≤
      exp (ε*j)*(W*(exp (ε*j) * (‖c‖^3)⁻¹)) + exp (-M*j) := by
  obtain ⟨d,hd,u,y,f,hf,hw⟩ := hX
  rw [one_mul] at hw
  have hs : 4*((d:ℝ)+e) < ‖(0:Site)-c‖ := by
    rw [zero_sub,norm_neg]
    linarith only [he,hd,hc']
  have h₁ := hf.mono (Set.Subset.refl _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) j))) le_rfl
  have hh := hp P hQ u v hs h₁ hZ
  rw [neutral] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul hw hm (TreeJet.Scalar.Charge.mass_pos ..) ((TreeJet.Scalar.Charge.mass_pos ..).trans hw))
    (exp_pos _).le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
