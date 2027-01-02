module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Sign

/-! Fix the branch of the two inverse roots using the very same
child sensor, its one-step output and the real mixed observation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical NonGaussian Real PowerSeries WordJet Reference TreeJet Recovery.Letter
open Recovery.Layer.Band.Tree (combine one)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {m j : ℕ} {A : Type} [Fintype A] [MeasurableSpace A]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ : ℝ}

def Signed (K : Channel (width m) A) (Q : Model (↥(box (Survey.extentBox m j)) → A))
    (lab : Fin 2 → A → ℝ) (q₁ q₀ : Letters A) (n₀ : ℕ) : Prop :=
  ∀ {a b : ℕ}, n₀ ≤ a → width m*a ≤ b → b < width m*(a+1) →
    ∀ {u v : Direction}, coeff 0 u = (√(cash lab q₀ a))⁻¹ →
      coeff 0 v = (√(cash lab q₁ b))⁻¹ → Exchange.Assembly.Sign K Q lab a v u

variable [MeasurableSingletonClass A] {K : Channel (width m) (A × Tag.Bits)}

theorem markers (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e ξ τ) (hm : 1 < width m) (hζ : 0 < ζ) :
    ∃ L₀ ≥ 1, ∃ n₀ ≥ 1, ∀ L ≥ L₀,
      ∀ {P : Sensor (A × Tag.Bits) 0 L} {P' : Sensor (A × Tag.Bits) 0 (combine m L)},
      P' = (Recovery.Layer.Band.Tree.one P m (Meet.Terminal.rule hc)).output →
      ∀ {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q₁ q₀ : Letters (A × Tag.Bits)},
      Exchange.Reads ν ψ e ξ τ β P q₁ → Exchange.Reads ν ψ e ξ τ β P' q₀ →
      ∀ {j : ℕ} {Q : Model (↥(box (Survey.extentBox m j)) → A × Tag.Bits)},
        Measured P ν Q → Signed K Q (fun i z => ζ * Tag.mark i z) q₁ q₀ n₀ := by
  obtain ⟨L₀,hL,n₀,hn,hs⟩ := Restore.Terminal.sign hν hc hf hm hζ
  refine ⟨L₀,hL,n₀,hn,?_⟩
  intro L hl P P' he β q₁ q₀ hv hw j Q hQ a b ha hb ht u v hu hv'
  exact hs L hl he hw hv ha hb ht hQ hu hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
