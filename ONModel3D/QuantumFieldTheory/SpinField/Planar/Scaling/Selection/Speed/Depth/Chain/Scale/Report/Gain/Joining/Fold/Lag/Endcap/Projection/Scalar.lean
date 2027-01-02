module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log

/-! Use a single measured sensor for the scalar insertion and the distant magnetic group. The cutoff and uniform norm are fixed before the external accuracy is requested. -/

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

def Reading (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (Q : Model (↥(domain m (C*j)) → A)) (N k : ℕ) (c : Site)
    (ε H M : ℝ) (Z : (↥(domain m (C*j)) → A) → Direction) : Prop :=
  ∃ L : ℕ, ∃ P : Sensor A 0 L, Repeated L P.read ∧ Measured P ν Q ∧
    Relay.Restore.Passive hc P (C*j) (TreeJet.Transfer.ring hν).choose ∧
    ∃ e : ℕ, 8*(e:ℝ) ≤ ‖c‖ ∧ ∃ v : Placed m N (C*j) e c,
      ∃ f : Entry.Output A (TreeJet.Layout.report m ((C*j)^N) e c) → Direction,
        Prediction Q k 1 ↑(TreeJet.Layout.outer m ((C*j)^N) e c) (v.sample hc) Z f
          (exp (H*j)) (exp (-M*j)) ∧
        ((v.sample hc).reference P (center 0 L c) (width L*e) (width L*e)).mass k 1 f ≤
          exp (ε*j) * (‖c‖^3)⁻¹

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Scalar (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction) : Prop :=
  ∀ k : ℕ, ∀ G ≥ (0:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ C : ℕ in atTop, ∃ σ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ M ≥ (0:ℝ), ∀ D ≥ 1,
    ∀ᶠ s in l,
      let j := Meet.depth w D s
      let S := domain m (C*j)
      ∀ hb : Baseline U s (-(j:ℤ)), ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ c : Site, (width m:ℝ)^j ≤ ‖c‖ → ‖c‖ ≤ exp (G*j) →
      ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
        let Q := table hb S x
        let Z := Relay.center Q ((Relay.Truncate.cut k (exp (σ*j)) ∘ V s j x y) ∘ crop hv)
        Reading (C := C) (j := j) hν hc Q N k c ε H M Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
