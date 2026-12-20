module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.HeightMag
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Infimum

/-! Amplitude domination on a maximizing face. The finite comparison
from Critical.Amplitude applies to a Gibbs component. For its magnetic
error only the two unobserved axes need vanishing plus magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped Topology unitInterval
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Replacement (plusMag continuous_plusMag)
open Amplitude (axis magnetic errorFactor continuous_magnetic magnetic_nonneg prediction
  continuous_prediction window gibbs_comparison lowerMean square siteMean tendsto_siteMean
  atSite_bounds continuous_atSite monotone_atSite atSite_window Saturated)
open Amplitude.Recovery (Test gap gap_eq gap_one)

variable {N : ℕ+} {e i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {D : Finset Site} {H : C(Record i j,ℝ)}

theorem Dominated.tendsto_sum_plusMag (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (S : Finset Site) :
    Tendsto (fun Λ => ∫ τ, ∑ x ∈ S, plusMag u β Λ τ x ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum S (f := fun x Λ => ∫ τ, plusMag u β Λ τ x ∂ν.toMeasure)
    (a := fun _ => (0 : ℝ)) (fun x _ => hν.tendsto_plusMag hβ u hu x)
  rw [Finset.sum_const_zero] at ht
  exact ht.congr' (Eventually.of_forall fun Λ => (integral_finsetSum S fun x _ =>
    (continuous_plusMag u β Λ x).integrable_of_hasCompactSupport (.of_compactSpace _)).symm)

theorem tendsto_magnetic (hν : Dominated β e ν) (hβ : 0 ≤ β) (hei : e ≠ i) (hej : e ≠ j)
    (D : Finset Site) :
    Tendsto (fun Λ => ∫ τ, magnetic i j β D Λ τ ∂ν.toMeasure) atTop (𝓝 0) := by
  have hx (k : Fin N) (hek : e ≠ k) : (axis k).val e = 0 := by
    simp [axis,EuclideanSpace.single,hek]
  have ht := ((hν.tendsto_sum_plusMag hβ (axis i) (hx i hei) (neighborhood D)).add
    (hν.tendsto_sum_plusMag hβ (axis j) (hx j hej) (neighborhood D))).const_mul (errorFactor β D)
  rw [add_zero,mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun Λ => ?_)
  have hi (k : Fin N) : Integrable (fun τ => ∑ x ∈ neighborhood D, plusMag (axis k) β Λ τ x)
      ν.toMeasure := (continuous_finsetSum _ fun x _ =>
    continuous_plusMag (axis k) β Λ x).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [magnetic,integral_const_mul,integral_add (hi i) (hi j)]

theorem dominated {F : (↥D → I) → ℝ} (hij : i ≠ j) (hβ : 0 ≤ β) (hei : e ≠ i) (hej : e ≠ j)
    (hν : Dominated β e ν) (hh : ∀ U, 0 ≤ H U) (hf : Continuous F) (hm : Monotone F)
    (hf0 : ∀ t, 0 ≤ F t) (hf1 : ∀ t, F t ≤ 1) :
    (∫ ξ, H (pr i j ξ) * F (window D i ξ) ∂ν.toMeasure) ≤
      ∫ ξ, H (pr i j ξ) * prediction β D F (pr i j ξ) ∂ν.toMeasure := by
  let A ξ := H (pr i j ξ) * prediction β D F (pr i j ξ)
  have hH := H.continuous.comp (continuous_pr i j)
  have hF := (continuous_prediction i j β hf).comp (continuous_pr i j)
  have hA : Integrable A ν.toMeasure :=
    (hH.mul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht := ((tendsto_magnetic hν hβ hei hej D).const_mul ‖H‖).const_add
    (∫ ξ, A ξ ∂ν.toMeasure)
  rw [mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (neighborhood D)] with Λ hΛ
  refine (gibbs_comparison hij hβ hν.1 hΛ hh hf hm hf0 hf1).trans ?_
  have hM := continuous_magnetic i j β D Λ
  have hi : Integrable (fun ξ => ‖H‖ * magnetic i j β D Λ ξ) ν.toMeasure :=
    (hM.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul,← integral_add hA hi]
  refine integral_mono ((hH.mul (hF.add hM)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hA.add hi) fun ξ => ?_
  simp only [mul_add,A]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (H.norm_coe_le_norm _)) (magnetic_nonneg i j hβ D Λ ξ))

theorem gap_nonneg {F : Test D} (hij : i ≠ j) (hβ : 0 ≤ β) (hei : e ≠ i) (hej : e ≠ j)
    (hν : Dominated β e ν) (hh : ∀ U, 0 ≤ H U) (hf : Monotone F) :
    0 ≤ gap i j β ν D H F := by
  let L := 2*‖F‖+1
  have hL : 0 < L := by unfold L; positivity
  let G : Test D := L⁻¹ • (F + ‖F‖ • (1 : Test D))
  have he (t) : G t = (F t + ‖F‖) / L := by
    simp only [G,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,div_eq_inv_mul]
  have hG : Monotone G := fun u v huv => by
    rw [he,he]
    exact div_le_div_of_nonneg_right (add_le_add (hf huv) le_rfl) hL.le
  have hb (t) : G t ∈ Set.Icc (0 : ℝ) 1 := by
    have ht := F.norm_coe_le_norm t
    rw [Real.norm_eq_abs,abs_le] at ht
    rw [he]
    refine ⟨div_nonneg (by linarith) hL.le,(div_le_one hL).mpr ?_⟩
    unfold L
    linarith
  have hd : 0 ≤ gap i j β ν D H G := by
    rw [gap_eq]
    exact sub_nonneg.mpr (dominated hij hβ hei hej hν hh G.continuous hG
      (fun t => (hb t).1) (fun t => (hb t).2))
  rw [show G = _ from rfl,map_smul,map_add,map_smul,gap_one,smul_zero,add_zero,smul_eq_mul] at hd
  exact nonneg_of_mul_nonneg_right hd (inv_pos.mpr hL)

theorem square_le_lowerMean (hij : i ≠ j) (hβ : 0 ≤ β) (hei : e ≠ i) (hej : e ≠ j)
    (hν : Dominated β e ν) (x : Site) :
    (∫ τ, (square i τ x).val ∂ν.toMeasure) ≤ lowerMean i j β ν x := by
  apply ge_of_tendsto (tendsto_siteMean i j hβ ν x)
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with S hs
  have hx := Finset.singleton_subset_iff.mp hs
  have hd := dominated hij hβ hei hej hν (H := 1) (fun _ => zero_le_one)
    (continuous_atSite S x) (monotone_atSite S x) (fun t => (atSite_bounds S x t).1)
      (fun t => (atSite_bounds S x t).2)
  simpa only [ContinuousMap.one_apply,one_mul,atSite_window hx,siteMean] using hd

theorem saturated_of_lowerMean (hij : i ≠ j) (hβ : 0 ≤ β) (hei : e ≠ i) (hej : e ≠ j)
    (hν : Dominated β e ν)
    (he : ∀ x, lowerMean i j β ν x ≤ ∫ τ, (square i τ x).val ∂ν.toMeasure) :
    Saturated i j β ν := by
  intro x
  rw [le_antisymm (square_le_lowerMean hij hβ hei hej hν x) (he x)]
  exact tendsto_siteMean i j hβ ν x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
