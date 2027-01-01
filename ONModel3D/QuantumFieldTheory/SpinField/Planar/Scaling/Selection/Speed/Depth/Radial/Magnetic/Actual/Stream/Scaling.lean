module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Perturb
import Mathlib.Tactic.Abel

/-! Linear identities for the scaled residual on a single edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

def scaled (y : ℕ → ℝ) (n : ℕ) (U : Time → Layers A) (s : Time) :=
  (y s.1^n)⁻¹ • U s

def dual (y : ℕ → ℝ) (n : ℕ) (S : ℕ → ℕ) (G : ∀ s : Time, Reverse.Row A (S s.1))
    (s : Time) := (y s.1^n)⁻¹ • G s

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {d b : ℝ} {u J : ℕ} {s : Time}

theorem scaled_field (hh : ∀ s, Homogeneous (q s))
    (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (ht : K.push (q s) = q (after s)) :
    fieldError hh hκ hq (scaled y n U) s ht =
      (y s.1^n)⁻¹ • fieldError hh hκ hq U s ht := by
  rw [fieldError,fieldError,scaled,scaled,
    Chain.Scale.Report.Gain.Carrier.summed_scale,Chain.Scale.Report.Gain.Carrier.summed_scale,
    map_smul,smul_sub]
  rfl

omit [Nonempty A] in
theorem scaled_row (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ s, Lower (q s) κ) (s : Time) :
    rowError hc hκ hq (S := S) (scaled y n U) (dual y n S G) s =
      (y s.1^n)⁻¹ • rowError hc hκ hq (S := S) U G s := by
  rw [rowError,rowError,← map_smul]
  rfl

theorem combine_field (hκ : 0 < κ) (hq : ∀ s, Lower (q s) κ)
    (hk : 1 ≤ J) (hd : 0 < d)
    (h₀ : Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s))
    (h₁ : Choice β (hh (after s)) J n d b u (y s.1) (V (after s)) (H (after s)) (U (after s)))
    (ht : K.push (q s) = q (after s)) :
    fieldError hh hκ hq (H+U) s ht =
      fieldError hh hκ hq H s ht + fieldError hh hκ hq U s ht := by
  simp only [fieldError,Pi.add_apply]
  rw [Residual.summed_add hk hd h₀.polynomial h₀.field,
    Residual.summed_add hk hd h₁.polynomial h₁.field,map_add]
  abel

omit [Nonempty A] in
theorem combine_row (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ s, Lower (q s) κ) (s : Time) :
    rowError hc hκ hq (S := S) U (G-F) s =
      rowError hc hκ hq (S := S) (H+U) G s - rowError hc hκ hq (S := S) H F s := by
  rw [rowError,rowError,rowError,← map_sub]
  apply congrArg
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact (add_sub_cancel_left (H s) (U s)).symm
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
