module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing the short displacements in a magnetic box. It suffices that
the critical law on the given sequence scales with dimension below 3/2.
The probe may be signed, and the two integer radii are rounded separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity boxSum_pos)
open Equator.Orbit (moving_mesh gain_eq_rpow)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ : ℝ}

def mesh (n : ℕ) : Spacing :=
  reciprocal (max n 1) (zero_lt_one.trans_le (le_max_right ..))

private theorem mesh_eq {n : ℕ} (hn : 0 < n) : mesh n = reciprocal n hn :=
  Subtype.ext (by simp only [mesh, reciprocal, max_eq_left (show 1 ≤ n from hn)])

private theorem vanishing {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    Vanishing (fun i => mesh (w i)) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw)).congr' ?_
  filter_upwards [hw.eventually_gt_atTop 0] with i hi
  rw [mesh_eq hi]
  rfl

/-- The susceptibility read by the raw probe, including the correction
for the number of lattice sites in one unit of volume. -/
def probeMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (n : ℕ) : ℝ :=
  probeNorm ν S p (mesh n) ^ 2 * (n : ℝ) ^ 3

private theorem mass_eq (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) {n : ℕ} (hn : 0 < n) :
    probeMass ν S p n =
      ((varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg (mesh n)).val *
        probeNorm ν S p (mesh n)) ^ 2 * boxSum ν n := by
  have hg := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have he := amplitude_sq_mul hg hn
  have hm : meshRadius (mesh n) = n := by
    rw [mesh_eq hn]
    exact meshRadius_reciprocal n hn
  have hm' : (mesh n).val = (n : ℝ)⁻¹ := by rw [mesh_eq hn]; rfl
  simp only [probeMass, Threshold.boxSum_eq, varianceUnit, hm, hm', mul_pow, inv_pow,
    div_inv_eq_mul]
  calc
    _ = (probeNorm ν S p (mesh n) ^ 2 * (n : ℝ) ^ 3) *
        (amplitude ν n ^ 2 * ((n : ℝ) ^ 3 * susceptibility ν n)) := by rw [he, mul_one]
    _ = _ := by ring

theorem mass_comparable (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ n in atTop,
      L * boxSum ν n ≤ probeMass ν S p n ∧ probeMass ν S p n ≤ U * boxSum ν n := by
  obtain ⟨L,U,hL,hU,h⟩ := probe_comparable hν hS hp
  refine ⟨L^2,U^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)).eventually h] with n hn hi
  rw [mass_eq hν S p hn]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hi.1 2) (boxSum_pos hν _).le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL.le.trans hi.1) hi.2 2) (boxSum_pos hν _).le⟩

/-- In the critical probe unit, the dot-product density has a lower
bound independent of the choice of subsequence. -/
theorem probe_density (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ hn : 0 < n,
      c ≤ (probeUnit ν S p (reciprocal n hn)).val ^ 2 * boxDensity ν n := by
  obtain ⟨_,U,_,hU,h⟩ := mass_comparable hν hS hp
  refine ⟨U⁻¹,inv_pos.mpr hU,?_⟩
  filter_upwards [h,(Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)).eventually
    (probe_pos hν hS hp)] with n hn hpos hnp
  change 0 < probeNorm ν S p (mesh n) at hpos
  have hM := hn.2
  rw [probeMass] at hM
  rw [← mesh_eq hnp]
  simp only [probeUnit, dite_eq_left hpos, boxDensity, inv_pow]
  rw [le_inv_mul_iff₀ (by positivity), le_div_iff₀ (by positivity),
    mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hU, mul_comm (boxSum ν n)]
  exact hM

/-- Only the probe ratio is asserted to converge. Comparability does
not imply convergence of the ratio of box susceptibilities. -/
theorem mass_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hu : Tendsto u atTop atTop) {hu' : ∀ i, 0 < u i}
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu' i)))
      atTop (𝓝 Q)) (hd : Scales Q Δ) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun i => probeMass ν S p (u i / a) / probeMass ν S p (u i))
      atTop (𝓝 ((a : ℝ) ^ (3 - 2 * Δ))⁻¹) := by
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hw : Tendsto (fun i => u i / a) atTop atTop :=
    (Nat.tendsto_div_const_atTop ha.ne').comp hu
  have hr : Tendsto (fun i => ((u i / a : ℕ) : ℝ) / u i) atTop (𝓝 (a : ℝ)⁻¹) := by
    simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr ha'.le)).comp
        (tendsto_natCast_atTop_atTop.comp hu)
  let v (i : ℕ) : Spacing := ⟨(mesh (u i / a)).val / (mesh (u i)).val,
    div_pos (mesh _).property (mesh _).property⟩
  have hv : Tendsto v atTop (𝓝 ⟨a, ha'⟩) := by
    apply tendsto_subtype_rng.mpr
    have ht := hr.inv₀ (inv_ne_zero ha'.ne')
    rw [inv_inv] at ht
    refine ht.congr' ?_
    filter_upwards [hw.eventually_gt_atTop 0] with i hi
    simp only [v, mesh_eq hi, mesh_eq (hu' i), reciprocal, inv_div, inv_div_inv]
  have h' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q) :=
    hl.congr fun i => by rw [mesh_eq (hu' i)]
  have ht := (moving_mesh hν hS hp (vanishing hu) h' hv).2
  have hm (i) : Dilation.mesh (v i) (mesh (u i)) = mesh (u i / a) :=
    Subtype.ext (div_mul_cancel₀ _ (mesh (u i)).property.ne')
  rw [gain_eq_rpow hν hS hp ⟨_,vanishing hu,h'⟩ hd] at ht
  have he : ((a : ℝ) ^ Δ) ^ 2 * ((a : ℝ)⁻¹) ^ 3 = ((a : ℝ) ^ (3 - 2 * Δ))⁻¹ := by
    rw [Real.rpow_sub ha', Real.rpow_ofNat, mul_comm 2 Δ, ← Real.rpow_mul_natCast ha'.le,
      inv_div, inv_pow, div_eq_mul_inv]
    norm_num
  rw [← he]
  refine ((ht.pow 2).mul (hr.pow 3)).congr fun i => ?_
  simp only [hm, probeMass, div_pow, div_mul_div_comm]

/-- Delete sufficiently small displacements, measured relative to a
previously fixed observation length. Both lengths use the original row. -/
theorem small_box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hu : Tendsto u atTop atTop) {hu' : ∀ i, 0 < u i}
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu' i)))
      atTop (𝓝 Q)) (hd : Scales Q Δ) (hΔ : Δ < 3/2)
    {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > a, ∀ᶠ i in atTop, boxSum ν (u i / b) ≤ ε * boxSum ν (u i / a) := by
  obtain ⟨L,U,hL,hU,h⟩ := mass_comparable hν hS hp
  have hy : 0 < 3 - 2 * Δ := by linarith
  have ht : Tendsto (fun b : ℕ => ((b : ℝ) ^ (3 - 2 * Δ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop)
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hz : 0 < ε * L * ((a : ℝ) ^ (3 - 2 * Δ))⁻¹ := by positivity
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and
    ((ht.const_mul U).eventually_lt_const (by rw [mul_zero]; exact hz))).exists
  have hb₀ := ha.trans hb
  have hr := Tendsto.eventually_lt ((mass_ratio hν hS hp hu hl hd hb₀).const_mul U)
    ((mass_ratio hν hS hp hu hl hd ha).const_mul (ε * L)) hb'
  refine ⟨b,hb,?_⟩
  filter_upwards [hr, hu.eventually h, ((Nat.tendsto_div_const_atTop hb₀.ne').comp hu).eventually h,
    ((Nat.tendsto_div_const_atTop ha.ne').comp hu).eventually h] with i hi h0 hb₁ ha₁
  have h0' := (mul_pos hL (boxSum_pos hν _)).trans_le h0.1
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right h0'] at hi
  apply le_of_mul_le_mul_left _ (mul_pos hU hL)
  calc
    _ = U * (L * boxSum ν (u i / b)) := mul_assoc ..
    _ ≤ U * probeMass ν S p (u i / b) := mul_le_mul_of_nonneg_left hb₁.1 hU.le
    _ ≤ ε * L * probeMass ν S p (u i / a) := hi.le
    _ ≤ ε * L * (U * boxSum ν (u i / a)) := mul_le_mul_of_nonneg_left ha₁.2 (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
