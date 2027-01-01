module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Frame
import Mathlib.Tactic.Positivity

/-! Transport the short-shift estimates from the recentered
physical comparison to the layer indices of the original series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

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


open Residual (on_slice slot time_limit)
open Actual.Stream (Data Match correction)
open Offset
open Real (exp)
open NonGaussian

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {k j n B : ℕ} {g : Filter ℕ} {Z : ℕ → ℕ → Letters A}
    {R a : ℕ → ℕ} {x : ℕ → X}

variable {hν : IsFreeBoundaryState betaChi ν}

theorem pin
    (hw : Frame l (length y) (fun s => R (a s)) (S ∘ a)
      (fun s => Z (a s)) hκ hc hν η)
    {hs' : ∀ s, N ≤ (S ∘ a) s}
    (hx : Placement.Point l g y R a p q Z D x)
    (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN (S := S ∘ a) hs')
    {G : Jet.Laws A X S}
    (hm : Match l y hh (S ∘ a) V H (correction hκ hq p (S ∘ a))
      (Placement.row G R a y x n) (order j) k) :
    Small m l (length y) (fun s => R (a s)) (fun s => Z (a s)) j
      (fun s => Polynomial.row (G (a s) (x s)) n (y s^8)) := by
  refine ⟨max k 4,hm.1.trans (le_max_left ..),fun B ε he => ?_⟩
  have hS : ∀ᶠ s in l, m+room B (length y s) ≤ (S ∘ a) s := by
    filter_upwards [hw.capacity 0 B,hw.top.eventually_ge_atTop m,
      hw.top.eventually_ge_atTop 1] with s hs ht h₁
    have hu : room (wider B) (length y s) ≤ extent m 0 B (length y s) :=
      (Translate.geometry m 0 (spread B (length y s)) (le_refl (room (wider B) (length y s)))).1
    have hv : m+room B (length y s) ≤ room (B+2) (length y s) :=
      room_sum h₁ (room_base (by omega) ht) (room_mono (Nat.le_succ _) _)
    have hh := room_mono (by unfold wider; omega : B+2 ≤ wider B) (length y s)
    omega
  have ht := (short h hm B hS he).and (hx.letters _ (by positivity))
  filter_upwards [index hx.scale B ht R a] with s hs i hi
  obtain ⟨z,hz,h₁,h₂⟩ := hs i hi
  rw [Placement.row,h₂,hz] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
