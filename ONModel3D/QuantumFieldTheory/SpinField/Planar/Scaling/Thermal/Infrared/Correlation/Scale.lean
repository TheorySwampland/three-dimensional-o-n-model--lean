module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Split

/-! Dyadic dilation acts on the centered trace with the two magnetic
weights. Doubling the small pair reserves one positive heat step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open Stress.Insertion
open Stress.Insertion.Radial hiding step
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (plain traceAt pairAt vacuum shift)
open Stress.Fixed.Shell.Plane (radius_sub)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ e a : ℝ} {u v : Config 2 2}

theorem chord_scale (u : Config 2 2) (Δ : ℝ) {t : ℝ} (ht : 0 < t) :
    chord Δ (t • u) = (t^(2*Δ))⁻¹ * chord Δ u := by
  rw [chord,chord,Pi.smul_apply,Pi.smul_apply,← smul_sub,radius_smul ht.le,
    Real.mul_rpow ht.le (show 0 ≤ radius (u 0 - u 1) from Real.sqrt_nonneg _),
    neg_mul,Real.rpow_neg ht.le]

variable (h : Dose.Leg.Geometry K Δ)

include h in
theorem charge_flow (hu : Good u) {t : ℝ} (ht : UnitRadius t) :
    flow (magneticExtension K) Δ t (charge K Δ u) =
      t^(2*Δ) • charge K Δ (t • u) := by
  rw [charge,charge,map_sub,map_smul,map_smul,Dose.Neutral.Dipole.flow_vacuum h ht,
    plain,plain,map_add,flow_state h.conformal h.bounded ht _ hu,
    flow_state h.conformal h.bounded ht _ hu,energy_eq _ _ ht.1,Nat.cast_ofNat,
    ← smul_add,chord_scale _ _ ht.1,smul_sub,smul_smul (t^(2*Δ)) (_ * _),
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht.1 (2*Δ)).ne',smul_comm]

theorem tick_succ (k : ℕ) : tick (k+1) * 2 = tick k := by
  rw [tick,tick,pow_succ,mul_inv,mul_assoc,inv_mul_cancel₀ two_ne_zero,mul_one]

def price (Δ : ℝ) (u : Config 2 2) := (2:ℝ)^(2*Δ) * Pair.prefactor Δ u

def dyadic (K : Kernel 2) (Δ : ℝ) (u v : Config 2 2) (k : ℕ) :=
  tick k ^ (2*Δ) * connected K Δ u (tick k • v)

include h in
theorem dyadic_eq (h₀ : Pair.UnitVacuum K Δ) (hn : ∀ i, u i ≠ 0)
    (hu : Good (inverted u)) (hv : Good ((2:ℝ) • v)) (k : ℕ) :
    dyadic K Δ u v k = price Δ u *
      ⟪charge K Δ (inverted u),flow (magneticExtension K) Δ (tick (k+1))
        (charge K Δ ((2:ℝ) • v))⟫_ℝ := by
  have hv' := hv.shrink (tick_unit (k+1)).1 (tick_unit (k+1)).2
  rw [smul_smul,tick_succ] at hv'
  have he : tick k^(2*Δ) = tick (k+1)^(2*Δ) * (2:ℝ)^(2*Δ) := by
    rw [← Real.mul_rpow (tick_unit _).1.le zero_le_two,tick_succ]
  rw [dyadic,read h h₀ hn hu hv',price,charge_flow h hv (tick_unit _),
    smul_smul,tick_succ,real_inner_smul_right,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
