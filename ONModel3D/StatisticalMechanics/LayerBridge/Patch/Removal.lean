module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Estimate
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Sample
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Trim

/-! Remove the discarded observations and replace the retained signs in a
single finite volume. The cost is uniform over the test and independent of the
number of cells except through their retained sites, os/vector/patch.md, lines 39–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}
open Activation (pr continuous_pr Record)
open Amplitude (length_nonneg length_le continuous_length)
variable {N : ℕ+} {i j : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {l h w s : ℕ}

private theorem integrable_cost_read (β : ℝ) (ρ : Site → ℝ) (x : Site) (e : A ⊆ D)
    (m : Measure (↥D → I)) [IsFiniteMeasure m] :
    Integrable (fun t => cost β A ρ x (read e t)) m := by
  let f (t : ↥D → I) := (ρ, read e t)
  have hf : Continuous f := continuous_const.prodMk (Amplitude.continuous_read e)
  change Integrable ((fun p : (Site → ℝ) × (↥A → I) => cost β A p.1 x p.2) ∘ f) m
  exact ((continuous_cost β A x).comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)

namespace Cover

variable (C : Cover l h B)

def freeTest (β : ℝ) (F : Record i j → C(↥B → Circle,ℝ)) (U : Record i j)
    (t : ↥C.region → I) : ℝ :=
  angular β C.region (Amplitude.length U) 0 0 t (trim C.sub C.kept (F U))

variable {F : Record i j → C(↥B → Circle,ℝ)}

theorem continuous_freeTest (β : ℝ) (hf : Continuous F) :
    Continuous (C.freeTest β F).uncurry :=
  continuous_angular_param β C.region ((continuous_length i j).comp continuous_fst)
    continuous_const continuous_const continuous_snd
    ((continuous_trim C.sub C.kept).comp (hf.comp continuous_fst))

theorem free_reading_bound (gB : B ⊆ D) (g : C.region ⊆ D) (hβ : 0 ≤ β)
    (U : Record i j) (hF : UnitTest B (F U)) :
    |alignedMean β D (Amplitude.length U) (pull gB (F U)) - reading g β (C.freeTest β F) U| ≤
      2 * ((B \ C.K).card : ℝ) +
      2 * ∑ x : ↥C.K, reading ((C.close x.property).trans g) β (localCost i j β h x) U := by
  let ρ := Amplitude.length U
  let H := trim C.sub C.kept (F U)
  refine (abs_sub_le _ (alignedMean β D ρ (pull g H)) _).trans
    (add_le_add (abs_alignedMean_trim hF C.sub C.kept gB g β ρ) ?_)
  let m := (squareLaw β D ρ).toMeasure
  let L (x : ↥C.K) (t : ↥D → I) :=
    cost β (cell h x) ρ x (read ((C.close x.property).trans g) t)
  have hl (x : ↥C.K) : Integrable (L x) m :=
    integrable_cost_read β ρ x ((C.close x.property).trans g) m
  have hu : Integrable (fun t => angular β D ρ ρ 0 t (pull g H)) m :=
    (continuous_angular _ _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv : Integrable (fun t => angular β C.region ρ 0 0 (read g t) H) m :=
    ((continuous_angular _ _ _ _ _ _).comp (Amplitude.continuous_read g)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change |(∫ t, angular β D ρ ρ 0 t (pull g H) ∂m) -
    ∫ t, angular β C.region ρ 0 0 (read g t) H ∂m| ≤ 2 * ∑ x, ∫ t, L x t ∂m
  rw [← integral_sub hu hv, ← integral_finsetSum _ (fun x _ => hl x), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hu.sub hv).abs
    ((integrable_finsetSum _ (fun x _ => hl x)).const_mul 2) (fun t => ?_))
  exact C.angular_bound g hβ (length_nonneg U) (length_le U) t (hF.trim C.sub C.kept)

theorem removal {hij : i ≠ j} (gB : B ⊆ D) (g : C.region ⊆ D) (hβ : 0 ≤ β)
    (ht : IsTranslationInvariant μ) (hr : Hidden.Retains hij β μ μ)
    (hs : ∀ y ∈ C.region, cell s y ⊆ D) (hf : Continuous F) (hF : ∀ U, UnitTest B (F U)) :
    (∫ ξ, |alignedMean β D (Amplitude.length (pr i j ξ)) (pull gB (F (pr i j ξ))) -
        reading g β (C.freeTest β F) (pr i j ξ)| ∂μ.toMeasure) ≤
      2 * ((B \ C.K).card : ℝ) + 2 * (B.card * expense i j β μ h s) := by
  let L (x : ↥C.K) (ξ : SpinConfiguration N) :=
    reading ((C.close x.property).trans g) β (localCost i j β h x) (pr i j ξ)
  have hl (x : ↥C.K) : Integrable (L x) μ.toMeasure :=
    integrable_reading _ β μ (continuous_localCost _ _ _ _ _)
  have hu := ((continuous_alignedMean_param β D (continuous_length i j)
    ((continuous_pull gB).comp hf)).comp (continuous_pr i j)).integrable_of_hasCompactSupport
      (μ := μ.toMeasure) (.of_compactSpace _)
  have hv := integrable_reading g β μ (C.continuous_freeTest β hf)
  have hw := (integrable_finsetSum Finset.univ (fun x _ => hl x)).const_mul (2:ℝ)
  refine (integral_mono (hu.sub hv).abs ((integrable_const _).add hw)
    (fun ξ => C.free_reading_bound gB g hβ (pr i j ξ) (hF _))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hw, integral_const, probReal_univ, one_smul,
    integral_const_mul,integral_finsetSum _ (fun x _ => hl x)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ _x : ↥C.K, expense i j β μ h s :=
      Finset.sum_le_sum fun x _ => cost_bound hβ ht hr ((C.close x.property).trans g)
        fun y hy => hs y (C.close x.property hy)
    _ = C.K.card * expense i j β μ h s := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card C.sub))
      (expense_nonneg _ _ hβ _ _ _)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
