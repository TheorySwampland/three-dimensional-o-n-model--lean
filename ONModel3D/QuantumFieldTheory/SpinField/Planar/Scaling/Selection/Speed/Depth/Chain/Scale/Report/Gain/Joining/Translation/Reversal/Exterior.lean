module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.DomainSize
import Mathlib.Tactic.Positivity

/-! The bound on the outer labels is independent of the central lattice and spherical admissibility tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

open Translation.Packet (inside contains Interior)
open Placement (ancestor)
open Block (width)
local notation "base" => (width m:ℝ)

open Spherical.Atlas (Resolution)
open Critical (Spacing)
open Experiment.Domain (zone)

theorem long_zone {b : ℝ} {d : ℕ → Spacing} {r₀ : ℕ → ℕ}
    (geo : Geometry m H r u δ) (R : Resolution) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, (r₀ n:ℝ) ≤ C*b^n) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ n in atTop,
      (region m (zone R n (r₀ n) (d n)) (q*n+1)).card ≤ (box (m+1)).card := by
  refine multi_count (Z := fun n => zone R n (r₀ n) (d n)) geo
    (C := C+8*(2*(R.N:ℝ))^3) (b := max b ((R.b:ℝ)^3))
    (hb.trans (le_max_left ..)) ?_
  filter_upwards [hr] with n hn x hx
  refine (Critical.mem_box_norm.mp (Experiment.Domain.subset R n (r₀ n) (d n) hx)).trans ?_
  rw [Nat.cast_add,R.count_eq,add_mul]
  exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hb) (le_max_left ..) n) hC))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right ..) n)
      (by positivity))

theorem zone_interior {d : Spacing} {r₀ : ℕ} (geo : Geometry m H r u δ)
    (R : Resolution) (hr : base^n/8 ≤ r₀) :
    Packet.Interior m n (region m (zone R n r₀ d)) :=
  region_interior geo fun _ hx =>
    Experiment.Domain.central _ _ _ _ (Critical.mem_box_norm.mpr (hx.trans hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
