module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reinsert the two probability laws before testing the row estimate. The power of the box size may depend on the desired order. -/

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

open Actual.Reverse (lift normAt_bound)
open Actual.Update (average)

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

theorem tested (hn : 4 ≤ n) (hj : 2*n+12 ≤ j) :
    ∃ a : ℕ, ∀ᶠ s in l, ∀ M (hM : M ≤ S s) (f : Actual.Reverse.Test A M),
      (∀ z, |f z| ≤ 1) →
      |(average (positive (hq (s,0)) hκ) M f + F (s,0) (lift hM f)) -
        (average (positive (hp (s,0)) hκ) M f + Gp (s,0) (lift hM f))| ≤
        2 * y s^n * (1+(M:ℝ))^a := by
  obtain ⟨k,b,_,hb⟩ := cost W route hv ho hm hy h he hn hj
  obtain ⟨a,ha⟩ := h.read n
  refine ⟨max a b,?_⟩
  filter_upwards [hy.pos,hb,ha] with s hs' hc ht M hM f hf
  have hh : 1 ≤ 1 + (M:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₀ := (hc.bound M hM f).trans (mul_le_of_le_one_right (by positivity)
    (normAt_bound _ _ zero_le_one hf))
  rw [LinearMap.sub_apply] at h₀
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (le_max_right a b)) (pow_nonneg hs'.le _))
  have h₂ := (ht M hM f hf).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (le_max_left a b)) (pow_nonneg hs'.le _))
  rw [mul_assoc]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
