module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Forcing
import Mathlib.Tactic.Abel

/-! Relate the ordinary response at the next depth to the actual moving derivative and its common insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Local.Level (Rows)
open Mark.Orbit (push)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)


variable {a : Spacing} {b : ℝ} (S : Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A) (hqu : q ≤ u)
    (hr : Report.Region S.grading u q S.r b)
    (h : Margin F q v u s a) (hq : q < 1/2) (hs : ∀ i, s ≤ ((Full.layout S).scale i).val)
    (V : Values n (Mass F q)) (X : A → Mass F q) (D : Values n (A → Mass F u))

local notation "N₀" => track S K hqu hr X
local notation "U₀" => raw S K (widen hqu S.η ∘ X)

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)

local notation "D₀" => ordinary S K hqu hr h hq hs V X D

theorem expression (j : ℕ) :
    D₀ (j+1) = Full.derivative S K hn ψ (fun _ => U₀ j) (D₀ j) +
      h.forcing S.η S.protect hq V (Power.pure 1 (N₀ j))
        (Full.layout S) hs (Full.probability K) := by
  rw [ordinary,step_eq,derivative]

variable {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    (p : Full.Chart S.η P R) (g : Full.Chart S.η Q R) (ht : Initial.Place.Invariant F R)
    {Y : ℕ → Values n (A → Mass F q)}
    {U : ℕ → (ι → ℝ) → A → Mass F u}

include p g ht

theorem recurrence (j : ℕ) (hy : Y j - expand hn ψ (fun _ => N₀ j) ∈ letterKernel P)
    (hu : Full.derivative S K hn ψ (U j) (D₀ j) -
      Full.derivative S K hn ψ (fun _ => U₀ j) (D₀ j) ∈ letterKernel Q) :
    D₀ (j+1) - Full.derivative S K hn ψ (U j) (D₀ j) -
      h.forcing S.η S.protect hq V (Y j) (Full.layout S) hs (Full.probability K) ∈
        letterKernel Q := by
  rw [expand_const] at hy
  have hh := (letterKernel Q).neg_mem ((letterKernel Q).add_mem hu
    (forcing p g ht S.protect hq V h (Full.layout S) hs (Full.probability K) hy))
  rw [expression S K hqu hr h hq hs V X D hn ψ j]
  convert hh using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
