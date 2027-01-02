module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Marked

/-! Pass to the limit in the actual terminal pressure and obtain a lower bound from its value at the empty graph. -/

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
variable (η : Wide) (d : Entries A F (r*(1/2+δ)) r)
    (W : A → Mass F u) (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (ht : Reading η o Placement.empty T) (hw : ∑ a, W a = Report.vacuum F u η)

open Filter
open scoped Topology
variable {K q : ℝ} {ι : Type} {f : Filter ι}
    {α : ι → ℝ} (a₁ : ι → Entries A F (r*(1/2+δ)) r)
    (hq : 1 ≤ q) (hK : Activity.size W ≤ K)
    (ha : ∀ᶠ i in f, Fast.On q (labels H U) (a₁ i) (α i))
    (h₀ : ∀ᶠ i in f, 0 ≤ α i)
    (hα : Tendsto α f (𝓝 0))

include ht hw hq hK ha h₀ hα

theorem pressure_limit : Tendsto (fun i => pressure g l η (a₁ i) W T) f (𝓝 1) := by
  have ht' := hα.eventually_le_const (show (0:ℝ) < 1 from zero_lt_one)
  have hs := (hα.const_mul (terminalRate F A η r K H U)).const_mul
    (‖T‖ * startSize F A (v₀) r η)
  rw [mul_zero,mul_zero] at hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hs)
  filter_upwards [ha,h₀,ht'] with i hi hi₀ hi'
  rw [Real.norm_eq_abs]
  exact pressure_close g l η (a₁ i) W T ht hw hq hi hi₀ hi' hK

theorem pressure_half :
    ∀ᶠ i in f, 1/2 ≤ pressure g l η (a₁ i) W T :=
  (pressure_limit g l η W T ht hw a₁ hq hK ha h₀ hα).eventually_const_le
    (half_lt_self zero_lt_one)

theorem pressure_ratio {z : ι → ℝ} {x : ℝ} (hz : Tendsto z f (𝓝 x)) :
    Tendsto (fun i => z i / pressure g l η (a₁ i) W T) f (𝓝 x) := by
  have he := hz.div (pressure_limit g l η W T ht hw a₁ hq hK ha h₀ hα) one_ne_zero
  rw [div_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
