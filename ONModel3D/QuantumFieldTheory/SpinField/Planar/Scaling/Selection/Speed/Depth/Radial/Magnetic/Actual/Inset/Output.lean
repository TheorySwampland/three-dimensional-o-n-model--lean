module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Restore
import Mathlib.Tactic.Linarith

/-! Carry the interior output to the smaller interval, then remove
the discount and the common power. -/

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

def Gained (l : Filter ℕ) (y : ℕ → ℝ) (hh : ∀ s, Homogeneous (q s))
    (S : ℕ → ℕ) (V H : Time → Layers A) (G : ∀ s : Time, Reverse.Row A (S s.1))
    (k n : ℕ) (B : ℝ) : Prop :=
  ∃ f : ℕ, ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∀ᶠ s in slice l y B,
    Cost (q s) (2*k) f (y s.1^(n+1)) (G s) ∧
    Rep (hh s) k d (y s.1^(n+1)) b (y s.1^(-(u:ℝ)))
      (summed (q s) (V s) - summed (q s) (H s))

omit [Nonempty A] in
theorem change_law {p q : Letters A} (hp : Homogeneous p) (hq : Homogeneous q)
    (he : p = q) {X : Layers A} {F : Reverse.Row A N} {D : ℝ}
    (h : Cost p (2*k) f C F ∧ Rep hp k d C d D (summed p X)) :
    Cost q (2*k) f C F ∧ Rep hq k d C d D (summed q X) := by
  subst q
  exact h

theorem output (hy : PositiveScale l y) (hγ : 0 < γ) (hg : γ*B ≤ 1/4)
    (hC : 0 < C) (hk : 1 ≤ k) (hd : 0 < d₀) (hb : 0 < b) (hR : 2*B ≤ R)
    (ht : ∀ᶠ s in slice l y (Residual.reach R), Ticket β hc hκ y hq hh S V H U G k M n f d b c e u v s)
    (hx : ∀ᶠ s in l, atCenter D hN S hs y G n s ≤ y s^2)
    (h : ∀ᶠ s in l, ∀ i : ℕ, 2*i ≤ 3*depth y R s →
      let z := pos (depth y R s) s i
      let E := C*discount γ z.2*(atCenter D hN S hs y G n s+y s^((3:ℝ)/2))
      Cost (q z) (2*k) (f+1) E (dual y n S G z) ∧
      Rep (hh z) k d₀ E d₀ (y s^(-(a₀:ℝ))) (summed (q z) (U z))) :
    Gained l y hh S V H G k n B := by
  let E := fun s : Time => C*discount γ s.2*(atCenter D hN S hs y G n s.1+y s.1^((3:ℝ)/2))
  have he : ∀ᶠ s in slice l y B, Cost (q s) (2*k) (f+1) (E s) (dual y n S G s) ∧
      Rep (hh s) k d₀ (E s) d₀ (y s.1^(-(a₀:ℝ))) (summed (q s) (U s)) :=
    Residual.out hy hR h
  have ha := amount hy hγ hg hC (X := atCenter D hN S hs y G n)
    (hx.mono fun _ h => ⟨norm_nonneg _,h⟩)
  have hsub := Residual.subinterval hy (show B ≤ Residual.reach R by
    unfold Residual.reach
    linarith only [hR,Nat.cast_nonneg (α := ℝ) R])
  have hy' := scale_slice hy B
  refine ⟨f+1,d₀,hd,min b d₀,lt_min hb hd,max u a₀+1,?_⟩
  filter_upwards [he,ha,ht.filter_mono hsub,hy'.pos,hy'.zero.eventually_le_const one_pos,
    prices hy' u a₀] with s ho hm hw hz hu hp
  exact restore hk hd hb hz hu hp hm.1 hm.2 ho.1 ho.2 hw.shifts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset
end
