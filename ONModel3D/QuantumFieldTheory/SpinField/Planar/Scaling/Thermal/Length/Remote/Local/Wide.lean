module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! The common ordinary scale on a double tile. Log convexity
extends the inner lower bound, and a larger fixed intact region
then absorbs the exit cost for every pair on the double tile. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Critical.Drop (axial)
open Weak (level level_pos level_sq)

variable {c d A D : ℝ}

structure Wide (β : Band) (d : ℝ) (L t : ℕ) : Prop where
  size : 12 ≤ L
  drop : 12 * axial (XY.freeState β) (L*t) ≤ d * level β t ^ 2
  lower : ∀ v ∈ box (12*t), 2*d * level β t ^ 2 ≤ spinTwoPoint (XY.freeState β) v

theorem wide (hc : 0 < c) :
    ∃ d > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ β : Band, ∀ t : ℕ,
      1 ≤ t → Inner β c t → Wide β d L t := by
  obtain ⟨a,ha,h⟩ := Record.Axis.regular_propagate hc pointDecayConstant_pos 36
  obtain ⟨M,_,hm⟩ := enlargement ha
  refine ⟨a/2,half_pos ha,max 12 M,le_max_left ..,fun L hL β t ht hi =>
    ⟨by omega,hm L (by omega) β t ht,?_⟩⟩
  have hb := in_band β.property
  have hl : c * level β t ^ 2 ≤ axial (XY.freeState β) (2*t) := by
    apply hi
    rw [mem_box_norm,Pi.norm_single,Int.norm_natCast]
    exact Nat.cast_le.mpr (by omega)
  have hu : axial (XY.freeState β) t ≤ pointDecayConstant * level β t ^ 2 := by
    rw [level_sq hb]
    exact Record.Axis.regular_upper (free_regular hb) ht
  intro v hv
  rw [show 2 * (a/2) = a by ring]
  refine (h (free_regular hb) ht (sq_pos_of_pos (level_pos hb ht)) hu hl).trans
    ((Return.Active.band β).magnetic_order.axis_le ?_)
  exact (NonGaussian.Charge.Cube.l1_le hv).trans (by omega)

theorem density_wide (hd : Density D c) (hc : 0 < c) :
    ∃ d > (0:ℝ), ∃ L₀ : ℕ, 12 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ β : Band, ∀ i : ℕ,
      (2:ℝ)^i * m β ≤ D → Wide β d L (2^i) := by
  obtain ⟨K,hK,hu⟩ := hd.magnetic_lower hc 6
  obtain ⟨d,hp,L₀,hL,he⟩ := wide (inv_pos.mpr hK)
  refine ⟨d,hp,L₀,hL,fun L hL' β i hi =>
    he L hL' β _ (one_le_pow₀ one_le_two) ?_⟩
  intro v hv
  rw [level_sq (in_band β.property),inv_mul_le_iff₀ hK]
  exact hu β i hi v hv

theorem regular_wide (hA : 0 < A) :
    ∃ d > (0:ℝ), ∃ L₀ T : ℕ, 12 ≤ L₀ ∧ 1 ≤ T ∧ ∀ L ≥ L₀, ∀ β : Band, ∀ t ≥ T,
      NonGaussian.Charge.Regular (X β) 1 A t → Wide β d L t := by
  obtain ⟨c,hc,T,hT,hi⟩ := inner_of_regular hA
  obtain ⟨d,hd,L₀,hL,he⟩ := wide hc
  exact ⟨d,hd,L₀,T,hL,hT,fun L hL' β t ht h =>
    he L hL' β t (hT.trans ht) (hi β t ht h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
