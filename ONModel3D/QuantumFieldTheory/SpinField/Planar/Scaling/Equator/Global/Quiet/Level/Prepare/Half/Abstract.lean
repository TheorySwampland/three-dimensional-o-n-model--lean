module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Preparation in the commutant of a half plane. The coefficient of
the error grows as the fourth power of the strength, while the operator
budget is independent of it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real Fan
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open UniqueCFT.Modular
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {Ω : H} {hM : Cyclic M Ω} {hM' : Cyclic M.commutant Ω}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A : ℝ}
    {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}

theorem DensityReads.prepares_half (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΩ : ‖Ω‖ ≤ 1) (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω)
    (ha : AngleReach j (standard hM hM') (tilt_preserving hν hS hp hQ))
    (hact : Acts M j hm c) (h : Upper (3-Δ) A F) (hA : 1 ≤ A)
    (hX : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    Prepares M Ω (j (fieldSource hx)) (prepareCost Δ * A^4) := by
  obtain ⟨b,hb,hl⟩ := id hQ
  have hxn := hX.one_le hν hS hb hl hn hΔ hr h hx
  have hx' : 1 ≤ ‖j (expVector hx)‖ := by rwa [LinearIsometry.norm_map]
  have hA' := zero_lt_one.trans_le hA
  have hσ := mul_pos hA' (prepareScale_pos Δ)
  intro k hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  let s := Fan.width (A * prepareScale Δ) k
  have hs : 0 < s := width_pos hσ hk'
  have hs₂ : 0 < A^2*s := mul_pos (sq_pos_of_pos hA') hs
  have herr : (sectorCost Δ+4) * (A^2*s) + (capCost+1)/k ≤
      prepareCost Δ * A^4 * (1+log k)/k := width_error Δ hA hk'
  by_cases he : 4*(A^2*s) ≤ 1
  · have hs' : s ≤ 1 := by
      have hh : s ≤ A^2*s := le_mul_of_one_le_left hs.le (one_le_pow₀ hA)
      linarith only [hh,he]
    obtain ⟨V,hV⟩ := (h.masked s).reads hu ⟨hΔ.1,by linarith only [hΔ.2]⟩
    have hv := hV.exp_mem hΔ hr (h.masked s) hA'
    have ht := hV.control hΔ hr (h.masked s) hA'
    have hfan := Fan.masked hν hS hp hQ hΔ hr hact h hA' hs hs' hV
    obtain ⟨B,hB,hbn,hbv⟩ := hfan.prepare hΩ hj ha hs hs' hσ hk' ht hv
    have hsec :
        ‖j (expVector hx) - j (expVector hv)‖ ≤ sectorCost Δ * (A^2*s) * ‖j (expVector hx)‖ := by
      rw [← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]
      exact hX.sector_error hν hS hb hl hn hΔ hr h hV hA hs he hx hv
    obtain ⟨Y,hY,hyn,hyv⟩ := Fan.normalize hx' hsec hB hbv
    rw [LinearIsometry.norm_map] at hyv
    refine ⟨Y,hY,hyn.trans (hbn.trans (budget_le hσ hk' hs')),?_⟩
    rw [fieldSource,map_smul]
    exact hyv.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)) hs₂.le)
      le_rfl).trans herr)
  · refine ⟨0,zero_mem _,by rw [norm_zero]; exact (exp_pos _).le,?_⟩
    rw [zero_apply,sub_zero,LinearIsometry.norm_map,
      fieldSource_norm hx (zero_lt_one.trans_le hxn)]
    have h₁ := mul_pos (sectorCost_pos Δ) hs₂
    have h₂ := div_pos (add_pos capCost_pos one_pos) hk₀
    refine le_trans ?_ herr
    linarith only [h₁,h₂,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
