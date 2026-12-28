module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Radial

/-!
# Reduction of the inner center contribution to single radial integrals

No other spectator is cut out of any of the resulting radial terms.
The integer cutoff may vary on the same schedule as the splitting width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

def radialIntegral (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (j : ℕ) (k : Fin n) : ℝ :=
  ∫ Y, radial j k Y * frozen K Δ B t f A k Y

def centerIntegral (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (j : ℕ) : ℝ :=
  ∫ q : Point 2 × Config 2 n, (1 - centerMask n j (Fin.cons q.1 q.2)) *
    magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) q

theorem frozen_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {t : Spacing} (ht : t.val ≤ 1) {u : ℝ} (hu : t.val ≤ u) (hu' : u ≤ 1)
    {j : ℕ} (hj : 2 * shellSize j ≤ d * u) (k : Fin n) :
    Integrable (fun Y => radial j k Y * frozen K Δ B t f A k Y) := by
  obtain ⟨_,_,hb⟩ := freeze_bound hν hS h B hf hA hd
  have hF := integrable_magneticSplit h.moments h.primary B t hf hA
  have hi : IntegrableOn (frozen K Δ B t f A k) (ball k (d*u)) := by
    have he := hF.integrableOn.sub (hb t ht u hu hu' k).1
    simpa only [Pi.sub_def, sub_sub_cancel] using! he
  exact (cut_abs (measurable_ball _ _) hi (radial_continuous _ _)
    (radial_le _ _) (fun _ => radial_near hj)).1

theorem center_sub_radial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {t : Spacing} (ht : t.val ≤ 1) {u : ℝ} (hu : t.val ≤ u) (hu' : u ≤ 1)
    {j : ℕ} (hj : 2 * shellSize j ≤ d * u) :
    centerIntegral K Δ B t f A j - ∑ k, radialIntegral K Δ B t f A j k =
      ∫ Y, radialError j
        (fun Z => magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Z 0, Fin.tail Z))
        (frozen K Δ B t f A) Y := by
  let F := fun Y : Config 2 (n+1) =>
    magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y)
  let G := fun k Y => radial j k Y * frozen K Δ B t f A k Y
  have hG (k) : Integrable (G k) := frozen_integrable hν hS h B hf hA hd ht hu hu' hj k
  have hc := (centerMask_smooth n j).continuous
  have hi : Integrable (fun Y => (1 - centerMask n j Y) * F Y) := by
    apply (integrable_magneticSplit h.moments h.primary B t hf hA).bdd_mul
      (continuous_const.sub hc).aestronglyMeasurable (c := 1)
    refine ae_of_all _ fun Y => ?_
    have hmask := centerMask_mem_Icc n j Y
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmask.2)]
    exact sub_le_self 1 hmask.1
  have he : centerIntegral K Δ B t f A j = ∫ Y, (1 - centerMask n j Y) * F Y := by
    rw [← integral_cons]
    simp only [F, Fin.cons_zero, Fin.tail_cons, centerIntegral]
  unfold radialError
  rw [he, integral_sub hi (integrable_finsetSum _ fun k _ => hG k),
    integral_finsetSum _ (fun k _ => hG k)]
  rfl

end Slice.Leg

open Slice

theorem magneticSplit_center_approx_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 3 < γ*(6 - 4*Δ)) (hγ' : γ ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ t in (atBot : Filter Spacing),
      ∀ j : ℕ, 2 * shellSize j ≤ d * t.val ^ γ →
        |Leg.centerIntegral K Δ B t f A j - ∑ k, Leg.radialIntegral K Δ B t f A j k| ≤
          C * t.val ^ η := by
  obtain ⟨C,η,hC,hη,hb⟩ := Leg.radial_bound hν hS h B hf hA hd hγ hγ'
  have hγ0 := (Leg.choose_power h.lower h.upper hγ hγ').1
  refine ⟨C,η,hC,hη,?_⟩
  filter_upwards [hb,eventually_le_atBot (⟨1,one_pos⟩ : Spacing)] with t ht h1 j hj
  have hu : t.val ≤ t.val ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge t.property h1 hγ'
  have hu' := Real.rpow_le_one t.property.le h1 (by linarith : 0 ≤ γ)
  rw [Leg.center_sub_radial hν hS h B hf hA hd h1 hu hu' hj, ← Real.norm_eq_abs]
  have he := (ht j hj).2
  simp only [← Real.norm_eq_abs] at he
  exact (norm_integral_le_integral_norm _).trans he

theorem magneticSplit_center_approx (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d)
    {γ : ℝ} (hγ : 3 < γ*(6 - 4*Δ)) (hγ' : γ ≤ 1) {j : Spacing → ℕ}
    (hj : ∀ᶠ t in (atBot : Filter Spacing), 2 * shellSize (j t) ≤ d * t.val ^ γ) :
    Tendsto (fun t => Leg.centerIntegral K Δ B t f A (j t) -
      ∑ k, Leg.radialIntegral K Δ B t f A (j t) k) atBot (𝓝 0) := by
  obtain ⟨C,η,_,hη,hb⟩ := magneticSplit_center_approx_bound hν hS h B hf hA hd hγ hγ'
  have hp := tendsto_spacing_zero.rpow_const (p := η) (Or.inr hη.le)
  rw [Real.zero_rpow hη.ne'] at hp
  have hlim := hp.const_mul C
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hb,hj] with t ht hsize
  rw [Real.norm_eq_abs]
  exact ht (j t) hsize

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
