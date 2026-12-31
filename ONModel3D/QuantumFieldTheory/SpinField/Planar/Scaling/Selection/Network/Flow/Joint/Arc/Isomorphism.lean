module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric

/-! Detector invertibility follows from its measured readings
on the coordinate arcs of order one. This test also fixes its
normalization at every higher cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Letter.Period.Magnetic.Germ
open Change (array array_read concrete_entry)
open Separated (along speed)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (Z i)) = 0)

local notation "V" => ι → ℝ
local notation "E" => (ι → ℝ) →L[ℝ] ι → ℝ

theorem invertible (P : E) (W : Letter.Period.Metric.Change ι (Separated.Quotient Z M))
    (he : ∀ i j, P (Pi.single j 1) i = ((W⁻¹).val.map (Separated.residue hz)) i j) :
    ∃ J : (V) ≃L[ℝ] (V), P = J.toContinuousLinearMap := by
  let R := (W⁻¹).val.map (Separated.residue hz)
  have hm : IsUnit R := (Units.isUnit W⁻¹).map (Separated.residue hz).toRingHom.mapMatrix
  have hP : ⇑P = R.mulVec := by
    funext x i
    rw [apply_eq_sum]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) ((concrete_entry i j P).trans (he i j))
  have h : Function.Bijective P := by
    rw [hP]
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hm,Matrix.mulVec_surjective_iff_isUnit.mpr hm⟩
  exact ⟨ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),(ContinuousLinearEquiv.coe_ofBijective P _ _).symm⟩

private theorem release {R : Type} [CommRing R] {T : Matrix ι ι R}
    (f : Matrix ι ι R →+* Matrix ι ι ℝ) (A : (Matrix ι ι R)ˣ) (K : Matrix ι ι R)
    (hK : f K = 1) (h : f ((T * A.val) * K) = 1) : f T = f (A⁻¹).val := by
  rw [map_mul,hK,mul_one] at h
  rw [← one_mul (f (A⁻¹).val),← h,← map_mul,mul_assoc,A.mul_inv,mul_one]

include hd in
theorem at_origin (P : (V) → E) (W : Letter.Period.Metric.Change ι (Separated.Quotient Z 1))
    (K : Matrix ι ι (Separated.Quotient Z 1))
    (hk : K.map (Separated.residue hz) = 1)
    (h : ∀ ψ : QuotientRing ι Z 1 →ₐ[ℝ] RealJet 1,
      (along le_rfl ψ).mapMatrix ((array Z 1 P * W.val) * K) *ᵥ speed ψ = speed ψ) :
    ∀ i j, P 0 (Pi.single j 1) i = ((W⁻¹).val.map (Separated.residue hz)) i j := by
  let f := (Separated.residue (M := 1) hz).toRingHom.mapMatrix (m := ι)
  have hu : f ((array Z 1 P * W.val) * K) = 1 := fixed_base hz hd h
  have hk' : f K = 1 := hk
  have hv := release (R := Separated.Quotient Z 1) (T := array Z 1 P) f W K hk' hu
  intro i j
  have he := congrArg (fun B => B i j) hv
  change Separated.residue hz (array Z 1 P i j) = _ at he
  rw [array_read,sample_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
