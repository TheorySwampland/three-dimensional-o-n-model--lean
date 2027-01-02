module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Detector

/-! Rebase a moving trial at the actual neighboring law. The same selected field carries every interior improvement and exposes the original physical detector. -/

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

open Chain.Scale.Report.Gain.Carrier.Balance (display)
open NonGaussian

set_option maxHeartbeats 900000 in
theorem linked (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (u : Setting ν δ hc β l y q S) (v : Setting ν δ hc β l y p S)
    (hr : Overlap.Uniform ν δ)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j) (_hj : 12 ≤ j) :
    Linked hc β hκ l y hp hq hh S D hN hs (V+layer p q P) H (Dual.moved hκ hq p S Gp) F Gp j := by
  refine ⟨initial h f g,?_,Dual.center_read h g,Dual.center h g⟩
  intro n k hn hj' he
  exact prepare h f g hν hδ u v hr he hn hj'

theorem link (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ (display hν).choose)
    (h : Stream.Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (u : Setting ν δ hc β l y q S) (v : Setting ν δ hc β l y p S)
    (hr : Overlap.Uniform ν δ)
    (f : Trial hc β hκ l y hq hh S H F T j)
    (g : Trial hc β hκ l y hp hhp S P Gp Tp j) (hj : 12 ≤ j) :
    ∃ W G, Linked hc β hκ l y hp hq hh S D hN hs W H G F Gp j :=
  ⟨_,_,linked hν hδ h u v hr f g hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney
end
