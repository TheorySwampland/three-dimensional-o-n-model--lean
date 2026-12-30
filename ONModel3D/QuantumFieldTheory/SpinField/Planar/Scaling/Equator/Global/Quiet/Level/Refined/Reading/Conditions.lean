module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Catalog
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Slice

/-! A countable union of exceptional sets suffices for all four
regions in a cut, all half-step rotations and all resolutions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Refined.Cell (Caps envelope Dilates Resolves)
open Loop.Time Filter MeasureTheory
open UniqueCFT.Entropy.Pulse (planeNet)

structure ExactAt (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) (n : ℕ) : Prop where
  caps : Caps M κ
  pair : ∀ i : Position n, ClosedPair M (envelope κ) (start i κ) (finish i κ)

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem almost_pair (q : Lower.Source G τ V) (hm : Dilates G) (θ : ℝ) (i : Position n) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch →
      let κ := Loop.Ratio.radius (θ,r)
      ClosedPair (Table.net G (θ,r)) (envelope κ) (start i κ) (finish i κ) := by
  have d := (arc_start i).family
  have e := (arc_finish i).family
  filter_upwards [Cell.almost_family d q hm θ,Cell.almost_family e q hm θ,
    Cell.almost_family (d.inter e) q hm θ,Cell.almost_family (d.union e) q hm θ]
    with r h₁ h₂ h₃ h₄ hr
  exact ⟨h₁ hr,h₂ hr,h₃ hr,h₄ hr⟩

theorem almost_exact (q : Lower.Source G τ V) (hm : Dilates G) (θ : ℝ) :
    ∀ᵐ r : ℝ, (θ,r) ∈ Loop.patch → ∀ n : ℕ,
      ExactAt (Table.net G (θ,r)) (Loop.Ratio.radius (θ,r)) n := by
  have he := ae_all_iff.mpr fun n : ℕ =>
    ae_all_iff.mpr fun i : Position n => almost_pair q hm θ i
  filter_upwards [Cell.almost_caps q hm θ,he] with _ h h' hr n
  exact ⟨h hr,fun i => h' n i hr⟩

variable {ι : Type*} [DecidableEq ι] {D : ι → Set ℂ}

def Displays (κ : ℝ) (n : ℕ) (D : ι → Set ℂ) : Prop :=
  ∀ i : Name n, Resolves (envelope κ) D (catalog κ i)

theorem Displays.core (d : Displays κ n D) : Resolves (envelope κ) D (core κ) :=
  d (.inl false)

theorem Displays.hull (d : Displays κ n D) : Resolves (envelope κ) D (hull κ) :=
  d (.inl true)

theorem Displays.start (d : Displays κ n D) (i : Position n) :
    Resolves (envelope κ) D (start i κ) :=
  d (.inr (i,false))

theorem Displays.finish (d : Displays κ n D) (i : Position n) :
    Resolves (envelope κ) D (finish i κ) :=
  d (.inr (i,true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
