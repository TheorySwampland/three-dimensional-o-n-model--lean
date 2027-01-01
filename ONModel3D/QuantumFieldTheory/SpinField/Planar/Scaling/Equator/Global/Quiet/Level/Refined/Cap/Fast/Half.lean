module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact positive arc readings with a common angular margin have the required rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Critical Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M N : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {Ω x y : H} {hM : Cyclic M Ω} {hM' : Cyclic M.commutant Ω}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R : ℝ}
    {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}

theorem half (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΩ : ‖Ω‖ ≤ 1) (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω)
    (ha : AngleReach j (standard hM hM') (tilt_preserving hν hS hp hQ))
    (hact : Fan.Acts M j hm c) (h : Upper (3-Δ) A F) (hA : 0 < A)
    (hX : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) (hs : s ∈ Ioc (0:ℝ) 1)
    (he : ∀ x, F x ≠ 0 → s*(x 2/x 0) ≤ 1) :
    Ready M Ω (j (fieldSource hx)) (slope s (A*prepareScale Δ)+1) := by
  obtain ⟨b,hb,hl⟩ := id hQ
  have hxn := hX.one_le hν hS hb hl hn hΔ hr h hx
  have hx' : 1 ≤ ‖j (expVector hx)‖ := by rwa [LinearIsometry.norm_map]
  have hσ := mul_pos hA (prepareScale_pos Δ)
  have h₁ : (fun x => F x * mask s x) = F := by
    funext x
    by_cases hz : F x = 0
    · rw [hz,zero_mul]
    rw [mask,smoothTransition.zero_of_nonpos (sub_nonpos.mpr (he x hz)),sub_zero,mul_one]
  have hV : DensityReads hu (future.indicator fun x => F x * mask s x) X := by
    rw [h₁]; exact hX
  have hfan := Fan.masked hν hS hp hQ hΔ hr hact h hA hs.1 hs.2 hV
  have ht := hX.control hΔ hr h hA
  have hv := slope_pos hs.1 hσ
  have hy := (j.norm_map _).trans (fieldSource_norm hx (zero_lt_one.trans_le hxn))
  refine ⟨le_add_of_nonneg_left hv.le,hy,fun k hk => ?_⟩
  obtain ⟨B,hB,hbn,hbv⟩ := hfan.prepare hΩ hj ha hs.1 hs.2 hσ
    (one_le_exp (mul_nonneg (zero_le_one.trans power_one) (zero_le_one.trans hk))) ht hx
  obtain ⟨Y,hY,hyn,hyv⟩ := Fan.normalize hx' (y := j (expVector hx)) (E := 0)
    (by rw [sub_self,norm_zero,zero_mul]) hB hbv
  rw [LinearIsometry.norm_map,zero_add] at hyv
  refine normalize hv hk hy hY (hyn.trans (hbn.trans (budget_le hs.1 hσ hk))) ?_
  rw [fieldSource,map_smul]
  exact hyv.trans (accuracy hk)

theorem Ready.transport (u : Motion H) (hΩ : u Ω = Ω)
    (hM : conjugate u M ≤ N) (he : u x = y) (h : Ready N Ω y A) :
    Ready M Ω x A := by
  refine ⟨h.one,by rw [← u.norm_map,he,h.unit],fun k hk => ?_⟩
  obtain ⟨B,hb⟩ := h.fit k hk
  let Y := u.conjStarAlgEquiv.symm B
  have hY : Y ∈ M.commutant := by
    refine mem_conjugate.mp ?_
    rw [← conjugate_commutant]
    exact UniqueCFT.Entropy.PulseWord.Algebra.anti hM hb.remote
  have hu (v : H) : u (Y v) = B (u v) := u.apply_symm_apply _
  refine ⟨Y,hY,?_,by rw [← u.norm_map,hu,hΩ,hb.unit],?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le fun v => ?_
    rw [← u.norm_map,hu]
    exact (B.le_of_opNorm_le hb.norm _).trans_eq (by rw [u.norm_map])
  rw [← u.norm_map,map_sub,hu,hΩ,he]
  exact hb.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
