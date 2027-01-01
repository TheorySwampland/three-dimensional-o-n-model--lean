module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Improve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Start

/-! Iterate the one-power gain at all required moments. Only the
final test cost is used at the detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset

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

open Meet (depth)
open Actual.Stream (Ready Ticket dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Meet.Green (discount discount_pos)
open Residual (reach)
open Critical
open Selection.Letter.Packet.Field (Model)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A} {R : ℕ} {γ C d₀ : ℝ}
    {a₀ : ℕ}

open Actual.Stream (Data Match Guess correction Resource)

variable [l.NeBot] [CompleteSpace X] (W : Physical.System ν w g Z D ε L)
    (route : RouteTo ν w.interior κ ε L g Z l y q S)
    (hv : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    {hs₀ : ∀ s, W.N ≤ S s} {r₀ : Route A (Word A m)}
    (h : Data ν δ w.interior w.U.letter r₀ μ hκ l y hp hq hh V D W.sites hs₀)
    (hr : Resource ν δ)
    (z : Guess w.interior w.U.letter hκ l y p hq hh D W.sites hs₀ H F T j)

omit [l.NeBot] [Nonempty A] in
theorem combine {i₀ : ℕ} (hi : 2 ≤ i₀)
    (h : ∀ i ≥ i₀, ∀ B > (0:ℝ), Gained l y hh S V H (G-F) i n B) :
    Match l y hh S V H G F (n+1) (2*i₀) := by
  refine ⟨by omega,fun B hB => ?_⟩
  constructor
  · obtain ⟨a,_,_,_,_,_,ha⟩ := h i₀ le_rfl B hB
    exact ⟨a,ha.mono fun _ e => e.1⟩
  intro J _
  obtain ⟨_,d,hd,b,hb,u,ht⟩ := h (max i₀ J) (le_max_left _ _) B hB
  exact ⟨d,hd,b,hb,u,ht.mono fun _ e =>
    e.2.mono (le_max_right _ _) le_rfl le_rfl le_rfl le_rfl⟩

include W route hv ho hm h hr z

theorem iteration (hn : 4 ≤ n) (hj : n+2 ≤ j) :
    ∃ k : ℕ, Match l y hh S V H (correction hκ hq p S) F n k := by
  induction n, hn using Nat.le_induction with
  | base => exact Stream.start h z
  | succ n hn ih =>
    obtain ⟨k,e⟩ := ih (by omega)
    obtain ⟨i₀,hi₀,hp'⟩ := Stream.prepare h hr z e hn (by omega)
    refine ⟨2*i₀,combine hi₀ ?_⟩
    intro i hi B hB
    exact improve W route hv ho hm hs₀ h.positive (center h z n) (hi₀.trans hi) hB (hp' i hi)

theorem cost (hn : 4 ≤ n) (hj : n+2 ≤ j) :
    ∃ k f : ℕ, ∀ᶠ s in l, Cost (q (s,0)) k f (y s^n)
      (correction hκ hq p S (s,0) - F (s,0)) := by
  obtain ⟨k,_,e⟩ := iteration W route hv ho hm h hr z hn hj
  obtain ⟨f,hf⟩ := (e 1 one_pos).1
  refine ⟨k,f,?_⟩
  filter_upwards [on_slice.mp hf,h.positive.large] with s hf hs
  exact hf 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
