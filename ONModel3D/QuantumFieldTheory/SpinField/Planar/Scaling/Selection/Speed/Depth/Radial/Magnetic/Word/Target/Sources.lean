module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp

/-! All ordinary words at one depth use the same physical sensor.
Retain its symmetry and the lower bound on each reference pair in the
units of the original and displaced spins. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Critical Filter Network Reference
open Network.Flow.Mark (Book)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ}

def Sources (ν : State) (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (β : Group3 →* Equiv.Perm A) (q : ℕ → ℤ → Letters A) (l : Filter ℕ)
    (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (N : ℕ → ℕ) (ε C M : ℝ) : Prop :=
  ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∀ j ∈ Finset.Icc (Meet.Weight.start C (F.size t)) (N s),
      ∃ L ≥ 1, ∃ U : Recovery.Letter.Sensor A 0 L,
        Carrier.Spin.Covariant β (Carrier.reader U) ∧ (Carrier.reader U).draw ν = q s (-(j:ℤ)) ∧
        ∀ w, Ready ε t j w →
          let W := marks b t j w
          ∀ i : Survey.Index W, leg ν ((W.get i).2.1 * width L) ≤ M *
            Real.sqrt (Survey.referenceMass (K := K) (g := g) (H := Survey.thickness 4 j)
              mark W (q s (-(j:ℤ))) i) * leg ν L

variable {ν : State} {K : Channel (width m) A} {g : ℕ} {mark : Fin 2 → A → ℝ}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → ℤ → Letters A} {l : Filter ℕ}
    {F : Flow.Frame κ} {b : Book κ} {P : ℕ → ℝ} {N : ℕ → ℕ} {ε C D M : ℝ}

theorem Sources.later (h : Sources ν K g mark β q l F b P N ε C M) (hle : C ≤ D) :
    Sources ν K g mark β q l F b P N ε D M := by
  filter_upwards [h] with s hs t ht j hj
  obtain ⟨h₀,h₁⟩ := Finset.mem_Icc.mp hj
  exact hs t ht j (Finset.mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hle).trans h₀,h₁⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
