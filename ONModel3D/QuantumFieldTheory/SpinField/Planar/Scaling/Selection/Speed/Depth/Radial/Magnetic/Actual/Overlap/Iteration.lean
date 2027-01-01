module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Iteration

/-! Agreement of the central detector removes the homogeneous
solution at every order of the interior iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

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

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Meet (depth)
open Actual.Inset (RouteTo atCenter)
open Critical
open Selection.Letter.Packet.Field (Model)

variable {g : Filter ℕ} {L : ℕ} {ρ : ℕ → Letters A}
    {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A}
    [l.NeBot] [CompleteSpace X] (W : Physical.System ν w g ρ D ε L)
    (route : RouteTo ν w.interior κ ε L g ρ l y q S)
    (hv : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    {hs₀ : ∀ s, W.N ≤ S s}
    (h : Setting ν δ w.interior w.U.letter l y q S) (hr : Uniform ν δ)
    (z : Trial w.interior w.U.letter hκ l y hq hh S V G Z j)
    (f : Trial w.interior w.U.letter hκ l y hq hh S H F T j)
    (he : ∀ᶠ s in l, Reverse.center D W.sites (hs₀ s) (G (s,0)) =
        Reverse.center D W.sites (hs₀ s) (F (s,0)))

include W route hv ho hm h hr z f he

theorem iteration (hn : 4 ≤ n) (hj : n+4 ≤ j) :
    ∃ k : ℕ, Match l y hh S V H G F n k := by
  induction n, hn using Nat.le_induction with
  | base => exact begin_match h.positive z f
  | succ n hn ih =>
    obtain ⟨k,e⟩ := ih (by omega)
    obtain ⟨i₀,hi₀,hp'⟩ := Overlap.prepare h hr z f e hn (by omega)
    have hx : ∀ᶠ s in l, atCenter D W.sites S hs₀ y (G-F) n s ≤ y s^2 := by
      filter_upwards [he] with s hs
      rw [atCenter,dual,map_smul,Pi.sub_apply,map_sub,hs,sub_self,smul_zero,norm_zero]
      exact sq_nonneg _
    refine ⟨2*i₀,Inset.combine hi₀ ?_⟩
    intro i hi B hB
    exact Inset.improve W route hv ho hm hs₀ h.positive hx (hi₀.trans hi) hB (hp' i hi)

theorem cost (hn : 4 ≤ n) (hj : n+4 ≤ j) :
    ∃ k f : ℕ, 2 ≤ k ∧ ∀ᶠ s in l, Cost (q (s,0)) k f (y s^n)
      (G (s,0) - F (s,0)) := by
  obtain ⟨k,hk,e⟩ := iteration W route hv ho hm h hr z f he hn hj
  obtain ⟨f,hf⟩ := (e 1 one_pos).1
  refine ⟨k,f,hk,?_⟩
  filter_upwards [on_slice.mp hf,h.positive.large] with s hf hs
  exact hf 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
