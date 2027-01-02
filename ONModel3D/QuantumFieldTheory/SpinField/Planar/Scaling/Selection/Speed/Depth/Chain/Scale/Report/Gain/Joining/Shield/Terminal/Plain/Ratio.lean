module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Limit

/-! Use the original pressure once, after evaluating the entire joint test. The law on the limiting box is unchanged by that last division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)


open Translation.Packet (empty_packet)
open Letter.Period.Magnetic.Recovery (reprice)
open Reference
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {θ : Wide} {Y₀ : A → Mass F u} {o' : F.Tables} {b : Table.Map F.Tone}
    {ν : Letters A} (hp : 0 < u) (hw : η.val ≤ θ.val)
    (hs : Flow.value F.cost F.period_pos o η.width =
      Flow.value F.cost F.period_pos (F.put o' θ.width b) θ.width)
    (ht : ∀ t : Letter.Pattern A, Letter.Period.Magnetic.Cylinder.read g.protect g.small θ o' b
      (Letter.Period.Magnetic.Cylinder.alphabet g.protect hp g.small θ Y₀ t) = Letter.frequency ν t)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "R" => reprice (F := F) (le_refl u) hw

open Meet.Taylor (table)

variable (d : Entries A F (r*(1/2+δ)) r)
    (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (he : Reading η o Placement.empty T)

open Filter
open scoped Topology
variable {K q : ℝ} {ι : Type} {f : Filter ι}
    {α : ι → ℝ} (a₁ : ι → Entries A F (r*(1/2+δ)) r)
    (hq : 1 ≤ q) (hK : Activity.size (reprice (F := F) (le_refl u) hw ∘ Y₀) ≤ K)
    (ha : ∀ᶠ i in f, Fast.On q (labels H U) (a₁ i) (α i))
    (h₀ : ∀ᶠ i in f, 0 ≤ α i)
    (hα : Tendsto α f (𝓝 0))

include hs ht hi he hq hK ha h₀ hα

theorem expected_ratio (hn : ∀ S x, 0 < entries ν S x) (z : Words A U → ℝ)
    (hz : ∀ x, |z x| ≤ 1) (hm : ∑ a, Y₀ a = Report.vacuum F u θ) :
    Tendsto (fun i => read g l η (empty_subset U) (start A F (v₀) r η) (a₁ i)
      (R ∘ Y₀) T z / pressure g l η (a₁ i) (R ∘ Y₀) T) f
      (𝓝 ((Meet.Taylor.table ν hn U).mean z)) := by
  have h₁ : ∑ a, (R ∘ Y₀) a = Report.vacuum F u η := by
    simp only [Function.comp_apply,← map_sum,hm,Letter.Period.Magnetic.Recovery.reprice_vacuum]
  exact pressure_ratio g l η (R ∘ Y₀) T he h₁ a₁ hq hK ha h₀ hα
    (expected_limit g l hp hw hs ht hi T he a₁ hq hK ha h₀ hα hn z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
