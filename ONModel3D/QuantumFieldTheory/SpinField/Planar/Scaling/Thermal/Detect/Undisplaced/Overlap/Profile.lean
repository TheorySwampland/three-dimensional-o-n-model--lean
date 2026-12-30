module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Overlap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

/-! One majorant of the pair moments of all Gaussian reports in one
block. It is fixed before the row, the masks and the amplitudes, for
blocks below the correlation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Overlap

open Scaling Scaling.Equator Scaling.Equator.Window
open Scaling.Equator.Window.Bridge Scaling.Equator.Window.Bridge.Overlap
open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Window.Prediction (Profile)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {D C ν η c d M : ℝ}
    {B : ℕ} {Λ S : Finset Site} {y : Site} {G : ℕ → ℝ}

private theorem magnetic_sq (hμ : Row β μ) (r : ℕ) :
    Window.Prediction.magnetic μ r ^ 2 = boxSum μ r / ((r:ℝ)+1)^3 :=
  Real.sq_sqrt (div_nonneg (hμ.boxSum_pos r).le (by positivity))

private theorem volume (hμ : Row β μ) (D : ℝ) (r : ℕ) :
    ((r:ℝ)+1)^3 * (D * Window.Prediction.magnetic μ r)^2 = D^2 * boxSum μ r := by
  rw [mul_pow,magnetic_sq hμ,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

/-- Transfer to the box sum of the row. -/
theorem normalized (hb : β ∈ Set.Icc 0 betaChi) (hμ : Row β μ) (hD : 1 ≤ D)
    (h : Profile G C ν) (hG : ∀ t ≤ B, G t = D * Window.Prediction.magnetic μ t)
    (ha : ∀ t ≤ B, Dose.arm β (box t) 0 ≤ G t)
    (hm : 0 < M) (hr : 1 ≤ B) (hv : move y (box (20*B)) ⊆ Λ)
    {I : Type} [Fintype I] (A : Channel ↥Λ I) (hA : ∀ i, 0 ≤ A.amp i)
    (he : ∀ u, A.price u ≤ M / boxSum μ B) (i j : Fin 2) (x z : ↥Λ)
    (hx : x.val ∈ move y (box (7*B))) (hz : z.val ∈ move y (box (7*B))) :
    A.moment (freeGraph hb.1 Λ) (observedSites Λ S) i j x z 2 ≤
      pairCost C ν (tax*(M*D^2)) * D^4 * kernel ν B S x.val z.val *
        (boxSum μ B / (B:ℝ)^3)^2 := by
  have hd := zero_lt_one.trans_le hD
  have hg (t : ℕ) (ht : t ≤ B) : boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2 := by
    rw [hG t ht,volume hμ]
    exact le_mul_of_one_le_left (hμ.boxSum_pos t).le (one_le_pow₀ hD)
  have he' (u) : A.price u ≤ M*D^2 / (((B:ℝ)+1)^3 * G B^2) := by
    rw [hG B le_rfl,volume hμ,mul_comm (D^2)]
    exact (he u).trans_eq (mul_div_mul_right _ _ (pow_ne_zero 2 hd.ne')).symm
  refine (pair (S := S) hb hμ h ha hg A hA (by positivity) he' hr hv i j x z hx hz).trans ?_
  have hc := pairCost_pos h.one ν (tax*(M*D^2))
  have hk := kernel_nonneg ν B S x.val z.val
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hr
  have hq := hμ.boxSum_pos B
  have hb' : Window.Prediction.magnetic μ B ^ 2 ≤ boxSum μ B / (B:ℝ)^3 := by
    rw [magnetic_sq hμ]
    exact div_le_div_of_nonneg_left hq.le (by positivity)
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right zero_le_one) _)
  rw [hG B le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hb' 2)
    (by positivity : 0 ≤ pairCost C ν (tax*(M*D^2)) * D^4 * kernel ν B S x.val z.val))
  exact le_of_eq (by ring)

/-- The arm probability of a row below the correlation length, with one
power profile that is constant beyond the given radius. -/
theorem arm_profile (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c d) :
    ∃ D C ν : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ 1/2 ≤ ν ∧ ν < 3/4 ∧
      ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)), Row β μ →
      ∀ R : ℕ, (R:ℝ) * Thermal.m β ≤ 1 →
      Profile (fun t => D * Window.Prediction.magnetic μ (min t R)) C ν ∧
      ∀ t ≤ R, Dose.arm β (box t) 0 ≤ D * Window.Prediction.magnetic μ (min t R) := by
  have he : 3/2 < 3/2 + min η (1/2) := lt_add_of_pos_right _ (lt_min hη (by norm_num))
  have he' : 3/2 + min η (1/2) ≤ 2 := by linarith only [min_le_right η (1/2)]
  obtain ⟨D,C,hD,hC,hp⟩ := Infrared.Panel.White.Matched.profile ht he he' (inv_pos.mpr hc)
  refine ⟨D,C,(3-(3/2 + min η (1/2)))/2,hD,hC,by linarith,by linarith,?_⟩
  intro β μ hμ B hmass
  rw [hμ.state]
  apply hp β hμ.band B
  intro R hR r hr₁ hrR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr₁
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr₁.trans hrR)
  have hs := hμ.state ▸ (hμ.boxSum_pos R).le
  have hq := (hg β hμ.band r R hr₁ hrR ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR)
    (m_nonneg (Length.in_band hμ.band))).trans hmass)).1
  have hq' : boxSum (XY.freeState β) r ≤ c⁻¹ * ((r:ℝ)/R)^(3/2+η) * boxSum (XY.freeState β) R := by
    rw [← inv_div,Real.inv_rpow (by positivity),← mul_inv,le_inv_mul_iff₀ (by positivity)]
    exact hq
  have hx := Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hR')
    ((div_le_one hR').mpr (Nat.cast_le.mpr hrR))
    (show 3/2 + min η (1/2) ≤ 3/2 + η from add_le_add le_rfl (min_le_left ..))
  exact hq'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hc.le)) hs)

/-- The exponent and the constant are fixed before the row. The bound
includes the diagonal and any union of at most 343 rectangles. -/
theorem uniform (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c) (hg : Reheat.Growth η c d)
    (hm : 0 < M) :
    ∃ γ F : ℝ, 1 < γ ∧ 0 < F ∧ ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
      (hμ : Row β μ) {B : ℕ}, 1 ≤ B → (B:ℝ) * Thermal.m β ≤ 1 →
      ∀ (y : Site) (Λ : Finset Site), move y (box (20*B)) ⊆ Λ →
      ∀ R : Finset (Site × Site), R.card ≤ 343 →
      ∃ K : Site → Site → ℝ, (∀ x z, 0 ≤ K x z) ∧
        (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), K x z ^ γ) ≤
          F*(B:ℝ)^6 ∧
        ∀ {I : Type} [Fintype I] (A : Channel ↥Λ I), (∀ i, 0 ≤ A.amp i) →
          (∀ u, A.price u ≤ M / boxSum μ B) → ∀ i j (x z : ↥Λ),
          x.val ∈ move y (box (7*B)) → z.val ∈ move y (box (7*B)) →
          A.moment (freeGraph hμ.pos.le Λ) (observedSites Λ (R.biUnion rect))
            i j x z 2 ≤ K x.val z.val * (boxSum μ B / (B:ℝ)^3)^2 := by
  obtain ⟨D,C,ν,hD,hC,hν₁,hν₂,hp⟩ := arm_profile ht hη hc hg
  let L := pairCost C ν (tax*(M*D^2)) * D^4
  have hl := zero_lt_one.trans_le hD
  have hL : 0 < L := mul_pos (pairCost_pos hC ..) (by positivity)
  have ht := cost_pos hν₁ hν₂ 343
  refine ⟨exponent ν,L ^ exponent ν * cost ν 343,exponent_gt hν₁ hν₂,by positivity,?_⟩
  intro β μ hμ B hr hmass y Λ hv R hk
  obtain ⟨h,ha⟩ := hp β μ hμ B hmass
  let S := R.biUnion rect
  refine ⟨fun x z => L * kernel ν B S x z,
    fun x z => mul_nonneg hL.le (kernel_nonneg ..),?_,?_⟩
  · have hu (x z : Site) : (L * kernel ν B S x z) ^ exponent ν =
        L ^ exponent ν * kernel ν B S x z ^ exponent ν :=
      Real.mul_rpow hL.le (kernel_nonneg ..)
    simp_rw [hu,← mul_sum]
    rw [mul_assoc (L ^ exponent ν)]
    exact mul_le_mul_of_nonneg_left
      (kernel_sum hr hν₁ hν₂ (c := y) (Finset.Subset.refl _) hk) (by positivity)
  intro I hI A hA he i j x z hx hz
  exact normalized ⟨hμ.pos.le,hμ.le⟩ hμ hD h
    (fun t ht => by simp only [min_eq_left ht]) ha hm hr hv A hA he i j x z hx hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Overlap
end
