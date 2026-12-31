module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Compare

/-! Initial representatives of arbitrary finite moment for the
same physical layer families on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter MeasureTheory NonGaussian Critical Reference Meet
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (prepare)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (family)
open Chain.Scale.Report.Gain.Interior (Available)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def Begins (ν : ProbabilityMeasure Ω) (η : ℝ) : Prop :=
  ∀ {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Q : FieldLaw 2} {Δ : ℝ} {m N L : ℕ} {v : Model Q Δ m A} {D : Detector A X}
    {l g : Filter ℕ} {w : ℕ → ℝ} {p : ℕ → ℤ → Letters A} {q : ℕ → Letters A}
    {κ ε : ℝ} {F G : ℕ → ℤ → Layers A}
    (_W : Physical.System ν v g q D ε L),
    ε ≤ η → Available ν v.interior ε l w (layers q) →
    (0:Site) ∉ v.K.cell → 0 < m → PositiveScale g w → Reserve g w → l ≤ g → g ≤ atTop →
    Linked l w N v.K v.q κ D p (layers q) →
    Chain.Scale.Report.Gain.Carrier.Spin.Drive.Source v.U.letter v.K l w p (layers q) F G →
    ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∃ u : ℕ,
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B * window (size D p (layers q) w N) s →
    ∀ hh : Homogeneous (layers q s i), let a := size D p (layers q) w N s
    Rep hh k c (a^((1:ℝ)/8)) d (a^(-(u:ℝ))) (summed (layers q s i)
      (Relative.variation (p s i) (layers q s i) (family v.U.letter F s i) (family v.U.letter G s i)))

theorem begins {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), Begins ν η := by
  obtain ⟨η,hη,L,C,hC,test⟩ := prepare.{0} hν
  obtain ⟨η',hη',L',hb⟩ := Sensor.bounds hν
  refine ⟨min η η',lt_min hη hη',?_⟩
  intro A X _ _ _ _ _ _ _ Q Δ m N L₀ v D l g w p q κ ε F G W hε ha ho hm hw hr hl ht h hs k hk B hB
  let _ := W.finite
  obtain ⟨ω,hω,hb⟩ := hb k hk
  have hc := hs.comparison W.builds test (L' := L') (η' := η') (k := k)
    ⟨ω,hω,hb m⟩ ha ho hm hε h.lower h.floor h.target h.source rfl hw hr hl ht h.depth hk
    hC W.positive one_pos 1
  exact origin h hk hc hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
