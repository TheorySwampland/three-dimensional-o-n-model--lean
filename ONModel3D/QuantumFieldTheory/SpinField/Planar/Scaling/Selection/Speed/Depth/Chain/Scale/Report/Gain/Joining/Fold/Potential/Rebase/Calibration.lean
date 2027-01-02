module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Base
import Mathlib.Tactic.Positivity

/-! Retain the actual background, the unique two letters and the original measured panels throughout the scalar iteration. Use the original calibration to compare a fixed physical direction at the two visits before testing it against any observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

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

section

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Joined (n : ℕ) : Prop :=
  ∀ x : ℕ → Modes V, (∀ᶠ s in l, ‖x s‖ ≤ y₀ s^8) →
    (∀ᶠ s in l, ‖addGap D₀ Z i.val x s‖ ≤ y₀ s^8) →
    Linked V.interior V.U.letter hκ l y₀ hz₁ hz₀ hh₀ S₀ D₀ C.W.sites Sₙ
      (A₀ + layer P₁ Q₁ (laterField C i n x)) (earlierField C i n x)
      (Actual.Whitney.Dual.moved hκ hz₀ P₁ S₀ (laterRow C i n x))
      (earlierRow C i n x) (laterRow C i n x) n

theorem unreset {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} {y : ℕ → ℝ} (hy : PositiveScale l y)
    (hx : ∀ᶠ s in l, ‖reset y x s‖ ≤ 1/2) :
    ∀ᶠ s in l, ‖x s‖ ≤ y s^8 := by
  filter_upwards [hy.pos,hx] with s hp hx
  have hi := hx.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  rw [reset,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pow_pos hp _)).le,
    inv_mul_le_iff₀ (pow_pos hp _),mul_one] at hi
  exact hi

theorem matching [FiniteDimensional ℝ (Modes V)] [l.NeBot] (h : Joined C i n)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ y₀ s^8) (hz : ∀ᶠ s in l, ‖x₀ s‖ ≤ y₀ s^8)
    (hk : 4 ≤ k) (hn : 2*k+12 ≤ n) :
    ∃ a : ℕ, Match l y₀ hh₀ S₀ (A₀ + layer P₁ Q₁ (laterField C i n x)) (earlierField C i n x)
      G₀ (earlierRow C i n x) k a := by
  let : CompleteSpace (Modes V) := FiniteDimensional.completeSpace ℝ _
  exact iteration C.W (both_route C i) (linked C).floor C.omitted C.positive
    (unit_positive (linked C).positive) (h x hx hz) (central C i n x (by omega)) hk hn

theorem sampled [FiniteDimensional ℝ (Modes V)] [l.NeBot] (h : Joined C i n)
    (hx : ∀ᶠ s in l, ‖reset y₀ x s‖ ≤ 1/2) (hz : ∀ᶠ s in l, ‖reset y₀ x₀ s‖ ≤ 1/2)
    (hξ : ‖ξ‖ ≤ 1) (hk : 4 ≤ k) (hn : 2*k+12 ≤ n) (b : Fin (n+1)) :
    Paired l y₀ hh₀ k (A₀ + moved P₁ Q₁ (sample p₀ j₁ x y₀ ξ n b))
      (sample p₀ j₀ x₀ y₀ ξ n b) := by
  let t := vary x y₀ ξ n b
  have he : addGap D₀ Z i.val t = vary x₀ y₀ ξ n b := by
    funext s
    simp only [t,addGap,vary,add_assoc]
  have hy := unit_positive (linked C).positive
  have ht : ∀ᶠ s in l, ‖addGap D₀ Z i.val t s‖ ≤ y₀ s^8 := by
    rw [he]
    exact vary_small hy hz hξ b
  obtain ⟨_,_,hu⟩ := matching C i h (vary_small hy hx hξ b) ht hk hn
  intro r hr B hB
  have hw := (hu B hB).2 r hr
  unfold earlierField at hw
  rw [he] at hw
  exact hw

end

section

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (input)
open Actual.Overlap.Neighbor
open Actual.Residual (slice)

variable [FiniteDimensional ℝ (Modes V)] [l.NeBot]
    {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem compare_mark (hp : (p₀).Certified) (h : Joined C i n)
    (hx : ∀ᶠ s in l, ‖reset y₀ x s‖ ≤ 1/2) (hz : ∀ᶠ s in l, ‖reset y₀ x₀ s‖ ≤ 1/2)
    (hn : 2*(k+11)+12 ≤ n)
    (hR : ∀ a ≥ (2:ℕ), ∀ b > (0:ℝ),
      Marked V.interior hκ l y₀ hz₁ hz₀ hh₀ A₀ b (n+1) a (k+11))
    (u : I) :
    Local l y₀ Q₁ k
      (fixed hκ hz₀ (moved P₁ Q₁ (mark p₀ (d.V u) j₁ x y₀ n)) -
        mark p₀ (d.V u) j₀ x₀ y₀ n) := by
  have hy := unit_positive (linked C).positive
  have hξ := (B.orthonormal.norm_eq_one u).le
  have hu := unreset hy hx
  have hv := unreset hy hz
  obtain ⟨⟨_,f₀⟩,⟨_,g₀⟩⟩ := mount C i n x hu hv (by omega)
  obtain ⟨a,hm⟩ := matching C i h hu hv (by omega : 4 ≤ k+11) hn
  have h₀ := input C (schedule 0) i
  have h₁ := present C i
  have h₂ := upcoming C i
  have hp₀ : Actual.Overlap.Neighbor.Position l l y₀ C.R j₀ Q₁ (p₀).q (reset y₀ x₀) :=
    ⟨hy,h₁.tends,h₁.room,reset_small hy hv,h₁.letters⟩
  have hp₁ : Actual.Overlap.Neighbor.Position l l y₀ C.R j₁ P₁ (p₀).q (reset y₀ x) :=
    ⟨hy,h₂.tends,h₂.room,reset_small hy hu,h₂.letters⟩
  obtain ⟨hc₀,hc₁⟩ := both_settings C i
  have hA : ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C, ∀ᶠ s in slice l y₀ b,
      Decays (Q₁ s) 2 e C (A₀ s) := by
    intro b hb
    obtain ⟨e,he,C,_,ht⟩ := h₀.base 1 le_rfl b hb
    exact ⟨e,he,C,ht.mono fun _ h => h.2.2⟩
  have ha := aligned (n := n) (j := k+6+4) h₀ f₀ g₀ hc₀ (p₀).shield
    ((signal_local p₀ hp₀ n).lower hy (by decide)) (signal_local p₀ hp₁ n)
    (Adjacent.placed hp₁ (d.solved u).tame n) hm (by omega) hR
  exact compare p₀ hp₀ hp₁ (d.solved u) hp hc₀ hc₁ h₀.near hz hx hξ
    (by omega : k+12 < n) hA
    (sampled C i h hx hz hξ (by omega : 4 ≤ k+6+1) (by omega)) ha hh₁

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
