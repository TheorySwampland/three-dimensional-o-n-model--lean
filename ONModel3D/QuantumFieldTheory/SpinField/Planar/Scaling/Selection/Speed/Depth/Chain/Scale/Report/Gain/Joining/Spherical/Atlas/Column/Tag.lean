module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Instrument
import Mathlib.Tactic.Ring

/-! The sign of a packet is determined by the number of sine
factors. The physical readout and the analytic graph have that same sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t} {s : Resolution}


open Mark (negative)
open Mark.Orbit (push)

namespace Packet

variable (c : Packet X t n)

theorem mass_neg {d' : ℝ} (hd : |d'-Δ| ≤ t.σ) :
    push negative (c.mass d') = ((-1:ℝ)^n) • c.mass d' := by
  rw [mass,group,map_smul,product_sign]
  simp_rw [t.mode_negative _ _ hd]
  have h := (c.box.product η X.h.fit.one X.h.upper).map_smul_univ
    (fun _ => (-1:ℝ)) (fun i => t.mode (c.color i) (c.frequency i).val d')
  simp only [neg_one_smul,prod_const,card_univ,Fintype.card_fin] at h
  rw [h,smul_comm]

theorem read_neg (f : Sample windowRadius → SpinTest 2) (ω : Field 2) :
    c.read f (-ω) = (-1:ℝ)^n * c.read f ω := by
  have he (e x : ℝ) : sine e (-x) = -sine e x := by
    simp [sine]
  rw [read,read]
  simp only [_root_.neg_apply,he,Finset.prod_neg,card_univ,Fintype.card_fin]
  ring

end Packet

namespace Selected

variable (c : Selected X t) {μ : FieldLaw 2}

def sign (j : Index Q Δ p) := (-1 : ℝ)^(c.probes j).1

theorem sign_sq (j : Index Q Δ p) : c.sign j ^ 2 = 1 := by
  rw [sign,← pow_mul,mul_comm,pow_mul]
  norm_num

theorem signed (s : Resolution) (hc : ConformalLaw μ Δ) (m : ℕ) (i : Fin (s.count m))
    (j : Index Q Δ p) (ω : Field 2) :
    ((c.instrument s hc).grid m).read i j (-ω) =
      c.sign j * ((c.instrument s hc).grid m).read i j ω := by
  have hn : mirrorField (-ω) = -mirrorField ω := by
    apply ContinuousLinearMap.ext
    intro f
    rfl
  change (c.side s hc).symm m i j (-ω) = c.sign j * (c.side s hc).symm m i j ω
  unfold Side.symm
  split
  · exact (c.probes j).2.read_neg _ _
  rw [Function.comp_apply,Function.comp_apply,hn]
  exact (c.probes j).2.read_neg _ _

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
