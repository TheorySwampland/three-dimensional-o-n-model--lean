module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Height.Common

/-! A shared height selection for the physical cover of either side
of the observation boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian Scaling.Equator.Window
open Ramp (Panel)
open Ramp.Shell (InBand Middle Motion)
open Stress.Fixed.Construction.Mesh.Height.Minimum (volume_cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root.Block
open scoped ENNReal Classical

variable {m n r : ℕ} {L : ℝ} {T : Finset Site}
open Filter

/-- Uniformly many centers and histories allow the precision to be
chosen after the tolerance but before the radius and the cover. -/
theorem offer {ν : Ramp.Channel.State} (hA : Ramp.Shell.Average ν) : Screen.Offer ν := by
  obtain ⟨n,_,h⟩ := hA
  intro m ε hε
  obtain ⟨C,hC,hB⟩ := h (cap m n) (cap_ge m n) (Band.margin n) (Band.margin_pos n)
  let N := ((m * 2 ^ m : ℕ) : ℝ)
  obtain ⟨L,hL,hcost,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_gt_atTop (N * C / ε)).and hB)).exists
  have hL₀ := zero_lt_one.trans_le hL
  have he : N * (C / L) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hL₀, mul_comm ε]
    exact (div_lt_iff₀ hε).mp hcost
  refine ⟨cap m n * L, mul_pos (zero_lt_one.trans_le (cap_ge m n)) hL₀, ?_⟩
  filter_upwards [hr, eventually_gt_atTop 0] with r hR hr₀ T hc ht
  exact common hc ht hr₀ hL (div_pos hC hL₀).le hε he
    (show Band.Offered ν n (cap m n) (Band.margin n) L r (ENNReal.ofReal (C/L)) from hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
