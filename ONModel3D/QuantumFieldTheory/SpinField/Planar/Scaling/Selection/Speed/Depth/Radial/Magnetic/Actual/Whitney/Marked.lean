module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tail

/-! A marked central perturbation is transported through the same posterior expansion as an ordinary small test. The potential here has not been centered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream (Data Match Ready)
open Actual.Overlap (Setting Trial Uniform)
variable {hhp : ∀ i, Homogeneous (p i)} {P : Time → Layers A}
    {G Gp : ∀ s : Time, Reverse.Row A (S s.1)}
    {Tp : ∀ s : Time, Update.Power.Pair A (S s.1)}

open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold

def column (hc : Meet.Mixing.Interior K) (hq : ∀ s, Lower (q s) κ) (hκ : 0 < κ)
    (d : ℕ) (H U : Time → Layers A) (s : Time) :=
  ∑ i ∈ range d, Potential.increment hc (positive (hq s) hκ) i (H s) (U s)

def Marked (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (l : Filter ℕ) (y : ℕ → ℝ)
    (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (hh : ∀ s, Homogeneous (q s)) (V : Time → Layers A) (B : ℝ) (d k n : ℕ) : Prop :=
  ∃ J ≥ (2:ℕ), ∀ e > (0:ℝ), ∀ b > (0:ℝ), ∀ u : ℕ,
    ∀ A₀ P U : Time → Layers A,
    (∀ᶠ s in slice l y B, Decays (q s) (2*J) e (y s.1^3) (A₀ s) ∧
      Shifts (hh s) (2*J) b (y s.1^(-(u:ℝ))) (summed (q s) (V s) - summed (q s) (A₀ s))) →
    (∀ᶠ s in slice l y B, Decays (p s) (2*J) e (y s.1^5) (P s) ∧
      Decays (p s) (2*J) e (y s.1^5) (U s)) →
    ∀ᶠ s in slice l y B, NormLE (q (after s)) k (y s.1^n)
      (summed (q (after s)) (sharpen (p (after s)) (q (after s)) (column hc hp hκ d P U s)) -
        summed (q (after s)) (column hc hq hκ d
          (fun i => A₀ i + sharpen (p i) (q i) (P i))
          (fun i => sharpen (p i) (q i) (U i)) s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
