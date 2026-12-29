module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Flat.Fixed
import Mathlib.Tactic.Linarith

/-! The uniform positive truncation estimate identifies the zero-curvature
limit with the large-radius limit of the flat-window response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction Filter Real Set
open Collision (State)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

def flatValue (Q : FieldLaw 2) (Δ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => measured Q Δ (s := 0) ⟨le_rfl,zero_le_one⟩
    (r := (n:ℝ)+1) (by positivity))

private theorem radii_atTop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem radius_error (C : ℝ) :
    Tendsto (fun n : ℕ => C/((n:ℝ)+1)^3) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp radii_atTop)

theorem flatValue_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (fun n : ℕ => measured (Rigid.normalizedLaw Q) Δ (s := 0) ⟨le_rfl,zero_le_one⟩
      (r := (n:ℝ)+1) (by positivity)) atTop (𝓝 (flatValue (Rigid.normalizedLaw Q) Δ)) := by
  obtain ⟨C,hC,hcut⟩ := positive_cut
  let v (n : ℕ) := measured (Rigid.normalizedLaw Q) Δ (s := 0) ⟨le_rfl,zero_le_one⟩
    (r := (n:ℝ)+1) (by positivity)
  have hstep {n m : ℕ} (hn : 512 ≤ (n:ℝ)+1) (hnm : n ≤ m) :
      v m - v n ∈ Icc 0 (C/((n:ℝ)+1)^3) :=
    hcut hν hS hp hQ (s := 0) ⟨le_rfl,zero_le_one⟩ (by positivity) (by positivity) hΔ hn
      (add_le_add (Nat.cast_le.mpr hnm) le_rfl) (by simp)
  have hc : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((radii_atTop.eventually_ge_atTop 512).and ((radius_error C).eventually_lt_const hε))
    refine ⟨N,fun n hn m hm => ?_⟩
    rcases le_total n m with hnm | hmn
    · have h := hstep (hN n hn).1 hnm
      rw [dist_comm,Real.dist_eq,abs_of_nonneg h.1]
      exact h.2.trans_lt (hN n hn).2
    · have h := hstep (hN m hm).1 hmn
      rw [Real.dist_eq,abs_of_nonneg h.1]
      exact h.2.trans_lt (hN m hm).2
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

theorem flat_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ hs : s ∈ Ioc (0:ℝ) 1,
      |response (calibrate hν hS hp hQ hd).2.1 hs - flatValue (Rigid.normalizedLaw Q) Δ| < ε := by
  have hcal := calibrate hν hS hp hQ hd
  obtain ⟨C,hC,hcut⟩ := response_cut
  have hε₀ : 0 < ε/3 := by positivity
  obtain ⟨n,h512,hsmall,hnear⟩ := ((radii_atTop.eventually_ge_atTop 512).and
    (((radius_error C).eventually_lt_const hε₀).and
      (Metric.tendsto_nhds.mp (flatValue_limit hν hS hp hQ hcal.1) _ hε₀))).exists
  let R := (n:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  let M := Rigid.normalizedLaw Q
  let x₀ := measured M Δ (s := 0) ⟨le_rfl,zero_le_one⟩ hR
  have hx₀ : |x₀-flatValue M Δ| < ε/3 := by
    rw [Real.dist_eq] at hnear
    exact hnear
  have hcont := measured_continuous_zero hcal.2.1 hcal.2.2 hcal.1 hR
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hcont _ hε₀
  have hnear₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => s*R^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hnear₀.mul_const (R^2)
  filter_upwards [ht.eventually_le_const one_pos,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ)] with s hsR hdist hs
  let z : Icc (0:ℝ) 1 := ⟨s,hs.1.le,hs.2⟩
  let x := measured M Δ z.2 hR
  let y := response hcal.2.1 hs
  have hz : dist z (⟨0,⟨le_rfl,zero_le_one⟩⟩ : Icc (0:ℝ) 1) < δ := hdist
  have hmid : |x-x₀| < ε/3 := by
    have h := hclose hz
    rw [Real.dist_eq] at h
    exact h
  have hy : y-x ∈ Icc 0 (C/R^3) := hcut hν hS hp hQ hd hs hR h512 hsR
  have hfar : |y-x| < ε/3 := by
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans_lt hsmall
  calc
    _ ≤ |y-x| + |x-flatValue M Δ| := abs_sub_le _ _ _
    _ ≤ |y-x| + (|x-x₀| + |x₀-flatValue M Δ|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ < ε := by linarith only [hfar,hmid,hx₀]

theorem profile_flat_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    Tendsto (fun s => profile (freeEnergy hν hS hp hQ hd) (3-Δ) s) (𝓝[>] 0)
      (𝓝 ((3-Δ)*flatValue (Rigid.normalizedLaw Q) Δ)) := by
  have hD : 0 < 3-Δ := by linarith only [(calibrate hν hS hp hQ hd).1.2]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [flat_limit hν hS hp hQ hd (ε/(3-Δ)) (div_pos hε hD),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 from one_pos))] with s he hs hs₁
  have h₀ : s ∈ Ioc (0:ℝ) 1 := ⟨hs,le_of_lt hs₁⟩
  rw [Real.dist_eq,profile_fixed hν hS hp hQ hd hc h₀,← mul_sub,abs_mul,abs_of_pos hD]
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hD).mp (he h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
