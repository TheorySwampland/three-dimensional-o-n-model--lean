module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Align the real marks on the two visits and recover their projected values at the required physical accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Selection.Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    (C : Calibration hν ε δ M st l w Z hκ r f)

open Meet.Trajectory (Position)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers valid_along)
open Actual.Residual (view unitScale unit_positive)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (now thenAt smaller earlierField laterField earlierRow laterRow addGap linked
  present upcoming both_settings both_route mount central iteration)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

section

variable (μ : Schedule) (i : Position l (Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1))

local notation "j₀" => now i.val
local notation "j₁" => thenAt i.val
local notation "S₀" => smaller C.S (now i.val) (thenAt i.val)
local notation "P₁" => view i.val (fun s => layers Z (s+1))
local notation "Q₁" => view i.val (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now i.val s))
  (C.geometry.floor (thenAt i.val s)))

open Finset

open Actual.Overlap.Neighbor (reset)
open Actual.Whitney (Linked Marked layer)
open Actual.Stream (Match)
open Actual.Reverse (Row)
open Exact (Local Paired)
open Chain.Scale.Report.Gain.Carrier (Decays)
local notation "A₀" => view i.val (difference V.U.letter P Q₀
  (fun s => spreadLayers f (s+1)) (spreadLayers f))
local notation "hz₀" => (fun s => (C.hz _ : Lower (Q₁ s) κ))
local notation "hz₁" => (fun s => (C.hz _ : Lower (P₁ s) κ))
local notation "hh₀" => (fun s => (C.hh _ : Homogeneous (Q₁ s)))
local notation "hh₁" => (fun s => (C.hh _ : Homogeneous (P₁ s)))
local notation "p₀" => Exact.profile C
variable {n k : ℕ} {x : ℕ → Modes V} {ξ : Modes V}
local notation "x₀" => addGap D₀ Z i.val x
local notation "G₀" => Actual.Whitney.Dual.moved hκ hz₀ P₁ S₀ (laterRow C i n x)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (input)
open Actual.Overlap.Neighbor (reset reset_small)
open Actual.Residual (slice)

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]
    {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Selection.Layer (displacement)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (gap_zero scale_le)
open Panel (sumWord)
local notation "offset" => displacement D₀ (layers Z)
variable {L N : ℕ}

def origin : Position l α := Position.fixed (linked C).positive 0

omit [FiniteDimensional ℝ (Modes V)] [l.NeBot] in
theorem gap (x : ℕ → X₀) (s : ℕ) :
    addGap D₀ Z (Subtype.val (origin C)) x s = (offset) s + x s := by
  rw [← gap_zero D₀ Z s]
  rfl

omit [FiniteDimensional ℝ (Modes V)] [l.NeBot] in
theorem size (s : ℕ) : α s = ‖(offset) s‖ + w s := by
  rw [Actual.size,Meet.scale,pow_one,gap_zero]

omit [FiniteDimensional ℝ (Modes V)] [l.NeBot] in
theorem half (hx : ∀ᶠ s in l, ‖x s‖ ≤ w s) :
    (∀ᶠ s in l, ‖reset y₀ x s‖ ≤ 1/2) ∧
    (∀ᶠ s in l, ‖reset y₀ (addGap D₀ Z (Subtype.val (origin C)) x) s‖ ≤ 1/2) := by
  have ha := (linked C).positive
  have hy := unit_positive ha
  refine eventually_and.mp ?_
  filter_upwards [hx,ha.pos,hy.pos,Actual.Residual.absorb_nat hy (by decide : 8 < 64) 2]
    with s hx hp hs ht
  have he : y₀ s^64 = α s := by simpa using Actual.Residual.unit_exact hp 1
  rw [he] at ht
  have hw (X : ℕ → X₀) (hh : ‖X s‖ ≤ α s) : ‖reset y₀ X s‖ ≤ 1/2 := by
    rw [reset,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos hs _)).le,
      inv_mul_le_iff₀ (pow_pos hs _)]
    linarith only [ht,hh]
  constructor
  · exact hw _ (hx.trans (by rw [size]; exact le_add_of_nonneg_left (norm_nonneg _)))
  refine hw _ ?_
  rw [gap,size]
  exact (norm_add_le ..).trans (add_le_add le_rfl hx)

end

section

local notation "j₀" => now (Subtype.val (origin C))
local notation "j₁" => thenAt (Subtype.val (origin C))
local notation "S₀" => smaller C.S (now (Subtype.val (origin C))) (thenAt (Subtype.val (origin C)))
local notation "P₁" => view (Subtype.val (origin C)) (fun s => layers Z (s+1))
local notation "Q₁" => view (Subtype.val (origin C)) (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now (Subtype.val (origin C)) s))
  (C.geometry.floor (thenAt (Subtype.val (origin C)) s)))

open Finset

open Actual.Overlap.Neighbor (reset)
open Actual.Whitney (Linked Marked layer)
open Actual.Stream (Match)
open Actual.Reverse (Row)
open Exact (Local Paired)
open Chain.Scale.Report.Gain.Carrier (Decays)
local notation "A₀" => view (Subtype.val (origin C)) (difference V.U.letter P Q₀
  (fun s => spreadLayers f (s+1)) (spreadLayers f))
local notation "hz₀" => (fun s => (C.hz _ : Lower (Q₁ s) κ))
local notation "hz₁" => (fun s => (C.hz _ : Lower (P₁ s) κ))
local notation "hh₀" => (fun s => (C.hh _ : Homogeneous (Q₁ s)))
local notation "hh₁" => (fun s => (C.hh _ : Homogeneous (P₁ s)))
local notation "p₀" => Exact.profile C
variable {n k : ℕ} {x : ℕ → Modes V} {ξ : Modes V}
local notation "x₀" => addGap D₀ Z (Subtype.val (origin C)) x
local notation "G₀" => Actual.Whitney.Dual.moved hκ hz₀ P₁ S₀ (laterRow C (origin C) n x)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (input)
open Actual.Overlap.Neighbor (reset reset_small)
open Actual.Residual (slice)

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]
    {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Selection.Layer (displacement)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (gap_zero scale_le)
open Panel (sumWord)
local notation "offset" => displacement D₀ (layers Z)
variable {L N : ℕ}

def Matched (n L : ℕ) :=
  Joined C (origin C) n ∧ ∀ a ≥ (2:ℕ), ∀ b > (0:ℝ),
    Marked V.interior hκ l y₀ hz₁ hz₀ hh₀ A₀ b (n+1) a (L+11)

omit [FiniteDimensional ℝ (Modes V)] [l.NeBot] in
theorem earlier (hx : ∀ᶠ s in l, ‖x s‖ ≤ w s) :
    Actual.Overlap.Neighbor.Position l l y₀ C.R j₀ Q₁ (p₀).q (reset y₀ x₀) := by
  have h := present C (origin C)
  exact ⟨h.scale,h.tends,h.room,
    (half C hx).2.mono fun _ hs => hs.trans (by norm_num),h.letters⟩

omit [FiniteDimensional ℝ (Modes V)] [l.NeBot] in
theorem later (hx : ∀ᶠ s in l, ‖x s‖ ≤ w s) :
    Actual.Overlap.Neighbor.Position l l y₀ C.R j₁ P₁ (p₀).q (reset y₀ x) := by
  have h := upcoming C (origin C)
  exact ⟨h.scale,h.tends,h.room,
    (half C hx).1.mono fun _ hs => hs.trans (by norm_num),h.letters⟩

include C in
omit [l.NeBot] in
theorem discard (hd : (offset) =O[l] w) (L N : ℕ) :
    ∀ᶠ s in l, ∀ u : ℕ, (u:ℝ) ≤ window w s^L → ∀ v : Test A u,
      (∀ z, |v z| ≤ (w s)⁻¹) →
      normAt (Z s) 2 (gate (Z (s+1)) (Z s) u v-v) ≤ w s^N := by
  have h₀ := input C (schedule 0) (origin C)
  have hn (a : ℕ) (ha : 2 ≤ a) :
      ∃ e, ∀ᶠ s in l, Chain.Scale.Report.distance a e (Z (s+1)) (Z s) ≤ y₀ s := by
    obtain ⟨e,h⟩ := h₀.near a ha 1 one_pos
    refine ⟨e,?_⟩
    filter_upwards [center h₀.positive h] with s hs
    simpa only [view,Actual.Residual.atOffset,origin,Meet.Trajectory.Position.fixed,
      Subtype.coe_mk,add_zero,layers,Depth.move,Int.toNat_natCast] using hs
  exact discarded (fun s => Meet.Reading.positive (C.hz s) hκ) hn C.axis.speed
    (linked C).positive (scale_le hd) rfl L N

end

section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open Actual.Whitney.Dual (gate)
open Actual.Reverse (normAt Test)
open Selection.Layer (displacement)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (gap_zero scale_le)
open Panel (sumWord)
local notation "offset" => displacement D₀ (layers Z)
variable {L N : ℕ}

theorem projected (hp : (p₀).Certified) (hd : (offset) =O[l] w)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ w s) (h : Matched C (k+1) (budget N))
    (hk : 2*(budget N+11)+12 ≤ k+1) (L : ℕ) (r : I) :
    ∀ᶠ s in l, ∃ b : ℝ, ∀ u : ℕ, window w s^2 ≤ u → (u:ℝ) ≤ window w s^L →
      normAt (Z s) 2 (sumWord (value p₀ d r s ((offset) s+x s) u) k + b • 1 -
        gate (Z (s+1)) (Z s) u (sumWord (value p₀ d r (s+1) (x s) u) k)) ≤ w s^N := by
  have h₀ := input C (schedule 0) (origin C)
  obtain ⟨hu,hv⟩ := half C hx
  have hi := compare_mark C (origin C) d hp h.1 hu hv hk h.2 r
  have h₁ := earlier C hx
  have h₂ := later C hx
  have hu' := Adjacent.placed h₂ (d.solved r).tame (k+1)
  have hv' := (Adjacent.placed h₁ (d.solved r).tame (k+1)).lower h₀.positive
    (by decide : 6 ≤ 7)
  have hW : ∀ᶠ s in l, w s ≤ α s := .of_forall fun s =>
    by rw [size]; exact le_add_of_nonneg_left (norm_nonneg _)
  have ht := uniform (M := N) C.axis.speed (linked C).positive (scale_le hd) hW rfl
    hκ hz₁ hz₀ hh₁ hh₀ h₀.near hu' hv' hi L
    (physical p₀ d h₂ hz₁ r k) (physical p₀ d h₁ hz₀ r k)
  filter_upwards [ht] with s hs
  obtain ⟨b,hb⟩ := hs
  refine ⟨b,fun u h₃ h₄ => ?_⟩
  have he := hb u h₃ h₄
  rw [gap] at he
  simpa only [view,Actual.Residual.atOffset,origin,Meet.Trajectory.Position.fixed,
    Subtype.coe_mk,now,thenAt,add_zero,layers,Depth.move,Int.toNat_natCast] using he

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate
end
