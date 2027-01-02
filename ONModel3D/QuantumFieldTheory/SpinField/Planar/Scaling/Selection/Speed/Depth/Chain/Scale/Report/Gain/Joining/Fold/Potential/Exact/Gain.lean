module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Restore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Return a physical interior estimate to its moving time interval with a gain on both components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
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
open scoped Classical RealInnerProductSpace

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
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Inset (RouteTo pos center_pos amount)
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Critical
open Selection.Letter.Packet.Field (Model)

variable {Q : FieldLaw 2} {Δ : ℝ} {w : Model Q Δ m A} {R : ℕ} {γ C d₀ : ℝ}

theorem small (hy : PositiveScale l y) :
    ∀ᶠ s in l, y s^2 + y s^2 ≤ y s^((15:ℝ)/8) := by
  simpa only [Real.rpow_natCast,two_mul] using
    absorb hy (by norm_num : (15:ℝ)/8 < ((2:ℕ):ℝ)) 2

omit [Nonempty A] in
theorem rename {p q : Letters A} {V : Layers A} {G : Reverse.Row A N} (h : p = q)
    (hv : Actual.Physical.Centered (summed q V))
    (ht : Cost p (2*k) f C G ∧
      (Actual.Physical.Centered (summed p V) →
        Source.Bound p k d (C+C) (summed p V))) :
    Cost q (2*k) f C G ∧ Source.Bound q k d (C+C) (summed q V) := by
  subst q
  exact ⟨ht.1,ht.2 hv⟩

def Gained (l : Filter ℕ) (y : ℕ → ℝ) (q : Time → Letters A)
    (S : ℕ → ℕ) (V : Time → Layers A) (G : ∀ s : Time, Reverse.Row A (S s.1))
    (k : ℕ) (B : ℝ) : Prop :=
  ∃ f : ℕ, ∃ d > (0:ℝ), ∀ᶠ s in slice l y B,
    Cost (q s) (2*k) f (y s.1) (G s) ∧
    Source.Bound (q s) k d (y s.1) (summed (q s) (V s))

omit [Nonempty A] in
theorem gain (hy : PositiveScale l y) (hγ : 0 < γ) (hg : γ*B ≤ 1/4)
    (hC : 0 < C) (hd : 0 < d) (hR : 2*B ≤ R)
    {x : ℕ → ℝ} (hx : ∀ᶠ s in l, 0 ≤ x s ∧ x s ≤ y s^2)
    (h : ∀ᶠ s in l, ∀ i : ℕ, 2*i ≤ 3*depth y R s →
      let z := pos (depth y R s) s i
      let E := C*discount γ z.2*(x s + y s^((3:ℝ)/2))
      Cost (q z) (2*k) f E (G z) ∧
      Source.Bound (q z) k d (E+E) (summed (q z) (V z))) :
    Gained l y q S V G k B := by
  let E := fun s : Time => C*discount γ s.2*(x s.1+y s.1^((3:ℝ)/2))
  have hs : ∀ᶠ s in slice l y B, Cost (q s) (2*k) f (E s) (G s) ∧
      Source.Bound (q s) k d (E s+E s) (summed (q s) (V s)) :=
    Residual.out hy hR h
  refine ⟨f,d,hd,?_⟩
  filter_upwards [hs,Actual.Inset.amount hy hγ hg (add_pos hC hC) hx] with s hs ha
  rw [add_mul,add_mul] at ha
  have he := hs.2.nonneg
  have h₀ : E s + E s ≤ y s.1 := ha.2
  exact ⟨hs.1.mono (by linarith only [he]) le_rfl le_rfl (by linarith only [he,h₀]),
    hs.2.mono le_rfl le_rfl h₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
