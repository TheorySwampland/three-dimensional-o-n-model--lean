module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Readout

/-! The lower constraints in the first-moment averaging argument.
Inserting the observed site gives an antitone function of all
finite regions, equal to the original prediction on a final set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

open Filter
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration N)}

def siteMean (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (x : Site) (D : Finset Site) : ℝ :=
  ∫ τ, prediction β D (atSite D x) (pr i j τ) ∂μ.toMeasure

def lowerMean (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (x : Site) : ℝ :=
  ⨅ D : Finset Site, siteMean i j β μ x (insert x D)

theorem siteMean_nonneg (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (x : Site) (D : Finset Site) : 0 ≤ siteMean i j β μ x D := by
  apply integral_nonneg
  intro τ
  exact mean_nonneg (fun _ => (density_pos _ _ _ _ _ _).le) fun t =>
    (atSite_bounds D x _).1

theorem siteMean_antitone (i j : Fin N) (hb : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :
    Antitone fun D : Finset Site => siteMean i j β μ x (insert x D) := by
  have hi (S : Finset Site) :
      Integrable (fun τ => prediction β S (atSite S x) (pr i j τ)) μ.toMeasure :=
    ((continuous_prediction i j β (continuous_atSite S x)).comp
      (continuous_pr i j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  intro D Λ hs
  refine integral_mono (hi _) (hi _) fun τ => ?_
  have h := prediction_antitone (Finset.insert_subset_insert x hs) hb (pr i j τ)
    (continuous_atSite _ x) (monotone_atSite _ x)
  rwa [atSite_read _ (Finset.mem_insert_self _ _)] at h

theorem tendsto_siteMean (i j : Fin N) (hb : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :
    Tendsto (siteMean i j β μ x) atTop (𝓝 (lowerMean i j β μ x)) := by
  have ht := tendsto_atTop_ciInf (siteMean_antitone i j hb μ x)
    ⟨0,by rintro _ ⟨_,rfl⟩; exact siteMean_nonneg _ _ _ _ _ _⟩
  apply ht.congr'
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with D hd
  rw [Finset.insert_eq_of_mem (Finset.singleton_subset_iff.mp hd)]

theorem square_le_lowerMean (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Replacement.Controlled β μ) (x : Site) :
    (∫ τ, (square i τ x).val ∂μ.toMeasure) ≤ lowerMean i j β μ x := by
  apply ge_of_tendsto (tendsto_siteMean i j hb.le μ x)
  filter_upwards [eventually_ge_atTop ({x} : Finset Site)] with D hd
  have hx := Finset.singleton_subset_iff.mp hd
  have he := dominated h hb hm hμ (H := 1) (fun _ => zero_le_one)
    (continuous_atSite D x) (monotone_atSite D x) (fun t => (atSite_bounds D x t).1)
      (fun t => (atSite_bounds D x t).2)
  simpa only [ContinuousMap.one_apply,one_mul,atSite_window hx,siteMean] using he

theorem saturated_of_lowerMean (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Replacement.Controlled β μ)
    (he : ∀ x, lowerMean i j β μ x ≤ ∫ τ, (square i τ x).val ∂μ.toMeasure) :
    Saturated i j β μ := by
  intro x
  rw [le_antisymm (square_le_lowerMean h hb hm hμ x) (he x)]
  exact tendsto_siteMean i j hb.le μ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
