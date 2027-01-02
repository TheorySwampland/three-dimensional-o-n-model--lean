module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Statement

/-! The clipped change of endpoint has a small detector error to every order. It is sufficient after dividing by the current degree in the interior iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Actual.Update (Layers)
open Actual.Residual (slice after Rep on_slice)
open Actual.Reverse (Cost)
open Actual.Inset (RouteTo atCenter)
open Actual.Stream (Match dual)
open Actual.Whitney (Linked)
open Critical
open Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}
    {H : Time → Layers A} {k j n : ℕ} {B : ℝ}
    {G F Gp : ∀ s : Time, Actual.Reverse.Row A (S s.1)}
    {g : Filter ℕ} {L : ℕ} {ρ : ℕ → Letters A}
    {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A}

variable [l.NeBot] [CompleteSpace X] (W : Actual.Physical.System ν w g ρ D ε L)
    (route : RouteTo ν w.interior κ ε L g ρ l y q S)
    (hv : Lower w.q κ) (ho : (0:Site) ∉ w.K.cell) (hm : 0 < m)
    {hs₀ : ∀ s, W.N ≤ S s}
    (hy : PositiveScale l y)
    (h : Linked w.interior w.U.letter hκ l y hp hq hh S D W.sites hs₀ V H G F Gp j)
    (he : ∀ᶠ s in l, Actual.Reverse.center D W.sites (hs₀ s) (F (s,0)) =
        Actual.Reverse.center D W.sites (hs₀ s) (Gp (s,0)) +
          D.read (p (s,0)) - D.read (q (s,0)))

include W route hv ho hm hy h he

theorem iteration (hn : 4 ≤ n) (hj : 2*n+12 ≤ j) :
    ∃ k : ℕ, Match l y hh S V H G F n k := by
  induction n, hn using Nat.le_induction with
  | base => exact h.start
  | succ n hn ih =>
    obtain ⟨k,e⟩ := ih (by omega)
    obtain ⟨i₀,hi₀,hp'⟩ := h.advance n k hn (by omega) e
    have hx : ∀ᶠ s in l, atCenter D W.sites S hs₀ y (G-F) n s ≤ y s^2 := by
      filter_upwards [hy.pos,h.center (n+2),he] with s hs' ht hc'
      rw [atCenter,dual,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hs' n)),
        inv_mul_le_iff₀ (pow_pos hs' n),← pow_add,Pi.sub_apply,map_sub,hc']
      exact ht
    refine ⟨2*i₀,Actual.Inset.combine hi₀ ?_⟩
    intro i hi B hB
    exact Actual.Inset.improve W route hv ho hm hs₀ hy hx (hi₀.trans hi) hB (hp' i hi)

theorem cost (hn : 4 ≤ n) (hj : 2*n+12 ≤ j) :
    ∃ k f : ℕ, 2 ≤ k ∧ ∀ᶠ s in l, Cost (q (s,0)) k f (y s^n)
      (G (s,0) - F (s,0)) := by
  obtain ⟨k,hk,e⟩ := iteration W route hv ho hm hy h he hn hj
  obtain ⟨f,hf⟩ := (e 1 one_pos).1
  refine ⟨k,f,hk,?_⟩
  filter_upwards [on_slice.mp hf,hy.large] with s hf hs
  exact hf 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
