module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Recurrence.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Degree

/-! Normalize shrinking antipodal dipoles by the energy
of the first visible layer. Their radial limit is the actual projected
dipole. The reflected transfer only uses an upper bound at the other
endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint

open Filter
open scoped Topology InnerProductSpace

open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress Stress.Geometry
open Stress.Insertion.Radial hiding orbit
open Stress.Fusion.Odd
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (shot unitAxis shot_axis flow_centered)
open Correlation (tick tick_unit tick_weight)
open Reheat.Reconstruction.Moment (weight_pow)
open Recurrence (Orbit orbit Growth Gram)
open Channel (ground)
variable {K : Kernel 2} {Δ e t J : ℝ}
    (h : Dose.Leg.Geometry K Δ) (hf : Channel.Floor K Δ e) (he : 0 < e)
    (ht : 0 < t) (hu : t < 1)

def seed (K : Kernel 2) (Δ e t : ℝ) (n : ℕ) :=
  ((tick n * t)^e)⁻¹ • shot K Δ (tick n*t) unitAxis

theorem initial (K : Kernel 2) (Δ e t : ℝ) :
    seed K Δ e t 0 = (t^e)⁻¹ • shot K Δ t unitAxis := by
  simp [seed,tick]

include h ht hu in
theorem evolve (e : ℝ) :
    seed K Δ e t = orbit e ((t^e)⁻¹ • shot K Δ t unitAxis) := by
  funext n
  have hs := tick_unit n
  have hh : tick n*t < 1 := (mul_le_of_le_one_left ht.le hs.2).trans_lt hu
  rw [seed,orbit,shot_axis ht hu,shot_axis (mul_pos hs.1 ht) hh,map_smul,
    flow_centered h hs ht hu,smul_smul,Real.mul_rpow hs.1.le ht.le,mul_inv,
    tick_weight,weight_pow,← inv_pow,Real.rpow_neg zero_le_two,inv_inv]

include h ht hu hf he

theorem limit : Tendsto (seed K Δ e t) atTop (𝓝 (ground h e)) := by
  let x := (t^e)⁻¹ • shot K Δ t unitAxis
  have hy : x - ground h e ∈ (Stress.Insertion.Radial.Band (magneticExtension K) Δ e)ᗮ := by
    have hy := Energy.cut_perp h.conformal h.bounded e (shot K Δ t unitAxis)
    have hz := Submodule.smul_mem _ ((t^e)⁻¹) hy
    rw [smul_sub,Channel.project h he hf ht hu,inv_smul_smul₀
      (Real.rpow_pos_of_pos ht e).ne'] at hz
    exact hz
  have ha : Tendsto tick atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
      Eventually.of_forall fun n => (tick_unit n).1⟩
  have hp := ((Threshold.vanish h.conformal h.bounded he.le hy).comp ha).add_const (ground h e)
  rw [zero_add] at hp
  rw [evolve h ht hu]
  refine hp.congr fun n => ?_
  change ((tick n)^e)⁻¹ • flow (magneticExtension K) Δ (tick n) (x-ground h e) +
    ground h e = orbit e x n
  rw [map_sub,smul_sub,Channel.ground_eigen h he hf _ (tick_unit n),
    inv_smul_smul₀ (Real.rpow_pos_of_pos (tick_unit n).1 e).ne',sub_add_cancel,
    orbit,tick_weight,weight_pow,← inv_pow,Real.rpow_neg zero_le_two,inv_inv]

theorem transfer {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {v : ℕ → Magnetic K Δ} {w : ℕ → F}
    (hb : FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension K) Δ J)) (hd : 2*e < J)
    (hg : Gram (seed K Δ e t) v w) (hv : Growth v ((2:ℝ)^e)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  have hs : Orbit e (seed K Δ e t) := by
    rw [evolve h ht hu]
    exact Recurrence.radial h.conformal h.bounded _ _
  refine Recurrence.transfer h.conformal h.bounded hs ?_ hb
    (by linarith only [he,hd]) hd hg hv
  intro d hh
  rw [initial]
  exact Submodule.smul_mem _ _ (hf _ ht hu _ hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint
end
