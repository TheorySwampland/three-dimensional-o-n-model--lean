module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample

/-! A finite separating test, a field observation kernel, and a
mean-square reading of each compact magnetic test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def center (n : ℕ) (i : Site) : Point 2 := (width n : ℝ)⁻¹ • embed i

def Restores (μ : FieldLaw 2) (U : ℕ → Sensor (Field 2) A) : Prop :=
  ∀ f : SpinTest 2, HasCompactSupport ⇑f →
    ∃ S : ℕ → Finset Site, ∃ g : ℕ → (Site → A) → ℝ,
      (∀ n, DependsOn (g n) (S n : Set Site)) ∧
      (∀ᶠ n in atTop, ∀ i ∈ S n, center n i ∈ tsupport ⇑f) ∧
      Tendsto (fun n => ∫ ω, ∫ y, (g n y - ω f)^2 ∂(U n).given ω ∂μ.toMeasure) atTop (𝓝 0)

def Covers (L : ℕ → Set Site) (V : Set (Point 2)) : Prop :=
  ∀ K : Set (Point 2), IsCompact K → K ⊆ V →
    ∀ᶠ n in atTop, ∀ i : Site, center n i ∈ K → i ∈ L n

def Separates (q : Letters A) (L R : Set Site) (S : Finset Site) (ε : ℝ) : Prop :=
  ∀ {Y : Finset Site} {g : (Site → A) → ℝ}, (Y : Set Site) ⊆ R ∪ S → Reads Y g →
    ∃ h : (Site → A) → ℝ, Reads S h ∧ ∀ {X : Finset Site} {f : (Site → A) → ℝ},
      (X : Set Site) ⊆ L ∪ S → Reads X f →
        |expect q (f*g) - expect q (f*h)| ≤ ε

structure Divides (μ : FieldLaw 2) (q : Letters A) (U : ℕ → Sensor (Field 2) A)
    (V W B : Set (Point 2)) (L R : ℕ → Set Site) (S : ℕ → Finset Site) : Prop where
  left : Covers L V
  right : Covers R W
  middle : Covers (fun n => S n) B
  draw : ∀ n, (U n).draw μ = q
  localize : ∀ᶠ n in atTop, ∀ i ∈ S n, ∀ a : A,
    Measurable[info B] fun ω => ((U n).read ω i).mass a
  separate : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, Separates q (L n) (R n) (S n) ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
