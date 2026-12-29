module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Interpolate
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm

/-! A continuous fourth-moment test at each displacement. Pairing
before averaging lets one sum the separate fourth-moment norms
without a factor depending on the number of old anchors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root

local notation "Ω" => SpinConfiguration 2

open FixedCenter.Large.Cylinder (sq_integral_mul_le)
open Selection.Letter.Packet.Field.Plane.Vertex (norm_pow_integral)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Observable}

omit [IsProbabilityMeasure μ] in
theorem fourth (hx : Continuous X) : lpNorm X 4 μ ^ 4 = ∫ σ, X σ^4 ∂μ := by
  have he (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show 4 = 2 * 2 by decide,pow_mul,pow_mul,sq_abs]
  simpa only [Nat.cast_ofNat,Real.norm_eq_abs,he] using
    norm_pow_integral (ρ := μ) hx.aestronglyMeasurable (p := 4) (by decide)

private theorem mixed (hx : Continuous X) (hy : Continuous Y) :
    (∫ σ, X σ * Y σ^3 ∂μ) ≤ lpNorm X 4 μ * lpNorm Y 4 μ ^ 3 := by
  have hx' : 0 ≤ lpNorm X 4 μ := lpNorm_nonneg
  have hy' : 0 ≤ lpNorm Y 4 μ := lpNorm_nonneg
  have h₁ : (∫ σ, X σ ^ 2 * Y σ ^ 2 ∂μ) ≤ lpNorm X 4 μ ^ 2 * lpNorm Y 4 μ ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,show 2*2 = 4 by decide,fourth hx,fourth hy]
    simpa only [Pi.pow_apply,← pow_mul,show 2*2 = 4 by decide] using
      sq_integral_mul_le (ρ := μ) (hx.pow 2) (hy.pow 2)
  refine le_of_sq_le_sq ?_ (by positivity)
  have h₂ := sq_integral_mul_le (ρ := μ) (hx.mul hy) (hy.pow 2)
  simp only [Pi.pow_apply,Pi.mul_apply,mul_assoc,← pow_succ',mul_pow,← pow_mul,show 2*2 = 4 by decide] at h₂
  rw [← fourth hy] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (by ring))

private theorem witness (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Continuous Y) :
    ∃ G : Observable, Continuous G ∧ (∫ σ, Y σ * G σ ∂μ) = lpNorm Y 4 μ ∧
      ∀ X : Observable, Continuous X → (∫ σ, X σ * G σ ∂μ) ≤ lpNorm X 4 μ := by
  rcases eq_or_lt_of_le (show 0 ≤ lpNorm Y 4 μ from lpNorm_nonneg) with he | hp
  · refine ⟨0,continuous_const,by simp [← he],?_⟩
    intro X _
    simp
  let L := lpNorm Y 4 μ
  refine ⟨fun σ => Y σ ^ 3 / L^3,(hy.pow 3).div_const _,?_,?_⟩
  · simp only [← mul_div_assoc,← pow_succ']
    rw [integral_div,← fourth hy]
    exact (div_eq_iff (pow_ne_zero _ hp.ne')).mpr (pow_succ' _ _)
  intro X hx
  simp only [← mul_div_assoc]
  rw [integral_div,div_le_iff₀ (pow_pos hp _)]
  exact mixed hx hy

private theorem interchange {Ξ : Type} [MeasurableSpace Ξ] (π : Measure Ξ)
    [IsProbabilityMeasure π] {F : Ξ → Observable}
    (hm : Measurable (fun x : Ξ × Ω => F x.1 x.2))
    {B : ℝ} (hb : ∀ ω σ, |F ω σ| ≤ B) {G : Observable} (hg : Continuous G) :
    Integrable (fun ω => ∫ σ, F ω σ * G σ ∂μ) π ∧
      (∫ σ, Mesh.Root.mean π F σ * G σ ∂μ) = ∫ ω, ∫ σ, F ω σ * G σ ∂μ ∂π := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_range hg).isBounded
  have hi : Integrable (fun x : Ξ × Ω => F x.1 x.2 * G x.2) (π.prod μ) := by
    refine Integrable.of_bound (hm.mul
      (hg.measurable.comp measurable_snd)).aestronglyMeasurable (B*C)
      (.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (hb _ _) (hC _ ⟨_,rfl⟩) (norm_nonneg _) ((abs_nonneg _).trans (hb x.1 x.2))
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  simp only [Mesh.Root.mean,integral_mul_const]

theorem sum_mean_le {Ξ : Type} [MeasurableSpace Ξ] (π : Measure Ξ)
    [IsProbabilityMeasure π] {F : Site → Ξ → Observable} {B C : ℝ} {s : Finset Site}
    (hm : ∀ u, Measurable (fun x : Ξ × Ω => F u x.1 x.2))
    (hb : ∀ u ω σ, |F u ω σ| ≤ B) (hc : ∀ u ω, Continuous (F u ω))
    (hy : ∀ u, Continuous (Mesh.Root.mean π (F u)))
    (h : ∀ ω, ∑ u ∈ s, lpNorm (F u ω) 4 μ ≤ C) :
    ∑ u ∈ s, lpNorm (Mesh.Root.mean π (F u)) 4 μ ≤ C := by
  choose G hg he hz using fun u => witness μ (hy u)
  let A (u : Site) (ω : Ξ) := ∫ σ, F u ω σ * G u σ ∂μ
  have hi (u) := interchange (μ := μ) π (F := F u) (hm u) (hb u) (hg u)
  have hu (u) : lpNorm (Mesh.Root.mean π (F u)) 4 μ = ∫ ω, A u ω ∂π :=
    (he u).symm.trans (hi u).2
  simp_rw [hu]
  rw [← integral_finsetSum _ (fun u _ => (hi u).1)]
  refine (integral_mono (integrable_finsetSum _ (fun u _ => (hi u).1))
    (integrable_const C) (fun ω => (Finset.sum_le_sum fun u _ =>
      hz u _ (hc u ω)).trans (h ω))).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
