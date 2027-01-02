module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table

/-! A common physical sensor for the near insertion and the magnetic input. The support and the orientation of the terminal ring are chosen after the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Critical MeasureTheory NonGaussian Filter Real WordJet TreeJet
open Reference (Channel Letters Expansion)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {m : ℕ}
    {K : Channel (width m) (A × Tag.Bits)}

local notation "Y" => A × Tag.Bits

def Claim (hν : IsFreeBoundaryState betaChi ν) (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ)
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm Y) (q : ℕ → ℤ → Letters Y)
    (l : Filter ℕ) (T : ℕ → ℕ) (U : ℤ → Expansion ℕ Y X)
    (V : ∀ (_ : ℕ) (j : ℕ), X → X → Word Y (j^2) → Direction) : Prop :=
  ∀ k : ℕ, ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∀ C ≥ 1, ∀ ε > (0:ℝ),
    ∃ σ₀ > (0:ℝ), ∀ σ ∈ Set.Ioc (0:ℝ) σ₀,
      ∃ H ≥ (1:ℝ), ∀ M ≥ (0:ℝ), ∀ L₀ : ℕ, ∀ᶠ a in late l T,
        let j := a.2
        let S := domain m (C*j)
        ∃ L ≥ L₀, ∃ P : Sensor Y 0 L, Exchange.Reads ν ψ e ξ τ β P (q a.1 (-(j:ℤ))) ∧
          Restore.Passive hc P (C*j) (TreeJet.Transfer.ring hν).choose ∧
          ∀ hb : Baseline U a.1 (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 →
          let Q := table hb S x
          Measured P ν Q ∧ ∀ y : X, ‖y‖ ≤ 1 → ∀ (c : Site) (d : ℕ),
          j^(4*N+8) ≤ d → d ≤ width m * width m^j → Placed m N (C*j) d c →
          ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
            Reading hc Q P N k d c (exp (H*j)) (exp (-M*j)) (exp (ε*j))
              (center Q ((Truncate.cut k (exp (σ*j)) ∘ V a.1 j x y) ∘ crop hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
