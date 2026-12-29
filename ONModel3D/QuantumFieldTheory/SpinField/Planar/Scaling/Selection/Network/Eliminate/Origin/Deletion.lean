module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Far
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Real free-wall inputs are represented against exterior tests by
normalized deletion weights times uniformly bounded wall readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report

local notation "Ω" => SpinConfiguration 2

/-- The normalized weight of removing the bonds incident to the inner cube. -/
def normalized (ν : ProbabilityMeasure Ω) (s : ℕ) : Observable :=
  fun σ => holeWeight (box (s / 2)) σ /
    (∫ τ, holeWeight (box (s / 2)) τ ∂ν.toMeasure)

private theorem shell_ae {ν : ProbabilityMeasure Ω} {s : ℕ} {D : ℝ} {Y Z : Observable}
    (hd : OuterBound ν s D) (hY : IsBoundedObservable Y) (hy : DependsOn Y (shell s : Set Site))
    (hZ : IsBoundedObservable Z) (hz : DependsOn Z (shell s : Set Site))
    (he : ∀ H : Observable, IsBoundedObservable H → DependsOn H (shell s : Set Site) →
      (∫ σ, Y σ * H σ ∂(freeCube s).toMeasure) =
        ∫ σ, Z σ * H σ ∂(freeCube s).toMeasure) :
    Y =ᵐ[ν.toMeasure] Z := by
  let L : Observable := Y - Z
  let Q : Observable := fun σ => L σ * L σ
  have hL : IsBoundedObservable L := hY.sub hZ
  have hl : DependsOn L (shell s : Set Site) :=
    fun _ _ h => congrArg₂ (· - ·) (hy h) (hz h)
  have hQ : IsBoundedObservable Q := hL.mul hL
  have hq : DependsOn Q (shell s : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hl h) (hl h)
  have hpos (σ : Ω) : 0 ≤ Q σ := mul_self_nonneg _
  have hzero : (∫ σ, Q σ ∂(freeCube s).toMeasure) = 0 := by
    have hpoint (σ : Ω) : Q σ = Y σ * L σ - Z σ * L σ := sub_mul _ _ _
    simp_rw [hpoint]
    rw [integral_sub ((hY.mul hL).integrable _) ((hZ.mul hL).integrable _), he L hL hl, sub_self]
  have hzero' : (∫ σ, Q σ ∂ν.toMeasure) = 0 := by
    have hh := hd Q hQ hq
    simp_rw [abs_of_nonneg (hpos _)] at hh
    exact le_antisymm (by simpa only [hzero, mul_zero] using hh) (integral_nonneg hpos)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hpos (hQ.integrable ν)).mp hzero'] with σ hσ
  change (Y σ - Z σ) * (Y σ - Z σ) = 0 at hσ
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hσ)

private theorem at_radius {ν : ProbabilityMeasure Ω} {r s : ℕ} {C D : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hrs : r ≤ s)
    (hC : 0 ≤ C) (hb : InnerBound 1 s r C) (hd : OuterBound ν s D) (X : Wall.Test r) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      (∀ σ, |F σ| ≤ (D * C) * prediction X.val r) ∧
      ∀ H : Observable, IsBoundedObservable H → DependsOn H (box s : Set Site)ᶜ →
        (∫ σ, X.val σ * H σ ∂ν.toMeasure) =
          ∫ σ, normalized ν s σ * F σ * H σ ∂ν.toMeasure := by
  obtain ⟨F, hF, hf, hbound, hfinite⟩ := finite hb hr hrs hC X.property.1 X.property.2
  let b := holeWeight (box (s / 2))
  let μ := freeCube s
  let m := ∫ σ, b σ ∂μ.toMeasure
  let mν := ∫ σ, b σ ∂ν.toMeasure
  let U := gibbsAverage (box s) b
  let Y := gibbsAverage (box s) X.val
  let Z : Observable := fun σ => (U σ / m) * F σ
  have hs := hr.trans_le hrs
  have hm : 0 < m := integral_holeWeight_pos _ _
  have hmν : 0 < mν := integral_holeWeight_pos _ _
  have hB : IsBoundedObservable b := .of_continuous (holeWeight_continuous _)
  have hBs := (holeWeight_support (box (s / 2))).mono (Finset.coe_subset.mpr (hole_inside hs))
  have hU : IsBoundedObservable U := hB.gibbsAverage _
  have hu : DependsOn U (shell s : Set Site) := on_shell hs hB.1 hBs
  have hUpos (σ : Ω) : 0 ≤ U σ :=
    integral_nonneg fun τ => (holeWeight_pos _ τ).le
  have hY : IsBoundedObservable Y := X.property.1.gibbsAverage _
  have hy : DependsOn Y (shell s : Set Site) :=
    on_shell hs X.property.1.1 (dependsOn_box_mono hrs X.property.2)
  have hZ : IsBoundedObservable Z := by
    simpa only [Z, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using
      (hU.smul m⁻¹).mul hF
  have hz : DependsOn Z (shell s : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (congrArg (· / m) (hu h)) (hf h)
  have hsame : Y =ᵐ[ν.toMeasure] Z := shell_ae hd hY hy hZ hz hfinite
  have hg := free_isGibbs hν
  have huv : mν = ∫ σ, U σ ∂ν.toMeasure := integral_update_of_gibbs hg _ (hB.integrable ν)
  have hum : m = ∫ σ, U σ ∂μ.toMeasure :=
    (free_updates (freeCube_interior hs le_rfl)).integral (hB.integrable μ)
  have hratio : mν / m ≤ D := by
    apply (div_le_iff₀ hm).mpr
    rw [huv, hum]
    have h := hd U hU hu
    simpa only [abs_of_nonneg (hUpos _)] using h
  let f : Observable := (mν / m) • F
  have hratio' := div_nonneg hmν.le hm.le
  refine ⟨f, hF.smul _, fun _ _ h => congrArg ((mν / m) * ·) (hf h), ?_, ?_⟩
  · intro σ
    change |mν / m * F σ| ≤ (D * C) * prediction X.val r
    rw [abs_mul, abs_of_nonneg hratio', mul_assoc D C]
    exact mul_le_mul hratio (hbound σ) (abs_nonneg _)
      (hratio'.trans hratio)
  · intro H hH hH'
    have hfilled (σ : Ω) (η : Pattern 2 (box s)) : H (fillRegion (box s) σ η) = H σ :=
      hH' fun _ h => dite_eq_right h
    have hf_ext : DependsOn F (box s : Set Site)ᶜ :=
      hf.mono fun _ h => (Finset.mem_sdiff.mp h).2
    have hFH (σ : Ω) (η : Pattern 2 (box s)) : F (fillRegion (box s) σ η) *
        H (fillRegion (box s) σ η) = F σ * H σ :=
      congrArg₂ (· * ·) (hf_ext fun _ h => dite_eq_right h) (hfilled σ η)
    have hl := integral_gibbsAverage_mul hg X.property.1 hH hfilled
    have hright := integral_gibbsAverage_mul hg hB (hF.mul hH) hFH
    calc
      _ = ∫ σ, Y σ * H σ ∂ν.toMeasure := hl.symm
      _ = ∫ σ, Z σ * H σ ∂ν.toMeasure :=
        integral_congr_ae (hsame.mono fun σ h => congrArg (· * H σ) h)
      _ = m⁻¹ * ∫ σ, U σ * (F σ * H σ) ∂ν.toMeasure := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun σ => ?_)
        simp only [Z, div_eq_mul_inv]
        ring
      _ = m⁻¹ * ∫ σ, b σ * (F σ * H σ) ∂ν.toMeasure := by rw [hright]
      _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun σ => ?_)
        change m⁻¹ * (b σ * (F σ * H σ)) = b σ / mν * (mν / m * F σ) * H σ
        field_simp [hm.ne', hmν.ne']

/-- Any bounded input on the radius-`r` free wall admits a uniformly
controlled deleted preparation when tested outside the radius-`64r` cube. -/
theorem prepare {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Wall.Test r,
      ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell (64 * r) : Set Site) ∧
        (∀ σ, |F σ| ≤ C * prediction X.val r) ∧
        ∀ H : Observable, IsBoundedObservable H → DependsOn H (box (64 * r) : Set Site)ᶜ →
          (∫ σ, X.val σ * H σ ∂ν.toMeasure) =
            ∫ σ, normalized ν (64 * r) σ * F σ * H σ ∂ν.toMeasure := by
  obtain ⟨C, hC, hinner⟩ := near_control Current.bounded_twist
  obtain ⟨D, hD, houter⟩ := outer_control hν Current.bounded_twist
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  filter_upwards [hinner, eventually_ge_atTop (1 : ℕ)] with r hi hr
  exact at_radius hν hr (by omega) hC.le (hi 1 le_rfl) (houter _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Deletion
