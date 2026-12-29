module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion.Moment

/-! With only the sign table observed, its prediction energy is the
pairing with the bounded posterior mean on the finite answer space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram
open Energy Energy.Answer
open Stress.Fixed.Gap.Report (Test)

local notation "Ω" => SpinConfiguration 2

theorem benefit_score {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} {m : ι → Ω → Fin 2 → ℝ} {θ : ℝ}
    (hf : Test f 1) (hm : ∀ i j, Test (fun σ => θ * m i σ j) 1) :
    ∃ q : (ι → Bit) → ℝ, (∀ a, |q a| ≤ 1) ∧
      tableBenefit μ ∅ f m θ = ∫ σ, f σ * score (fun i j => θ * m i σ j) q ∂μ := by
  let q (a : ι → Bit) := predict (tableWeight μ m θ a) ∅ f XY.aligned
  refine ⟨q,fun a => (predict_test (tableWeight μ m θ a) ∅ hf).2 _,?_⟩
  have hq (a : ι → Bit) (σ : Ω) : predict (tableWeight μ m θ a) ∅ f σ = q a :=
    predict_local (tableWeight μ m θ a) ∅ f (fun _ hi => by simp at hi)
  have he (a : ι → Bit) : benefit (tableWeight μ m θ a) ∅ f =
      ∫ σ, tableDensity m θ a σ * (f σ * q a) ∂μ := by
    rw [← pair_self (tableWeight μ m θ a) ∅ hf]
    simp_rw [hq]
    exact integral_tableWeight μ hm a _
  have h (a : ι → Bit) : Integrable (fun σ => f σ * (tableDensity m θ a σ * q a)) μ := by
    have ht := Energy.Deletion.product_test (fun i => by
      have h := density_test (hm i) (a i)
      exact (show Test (density (m i) θ (a i)) 1 from
        ⟨h.1,fun σ => (h.2 σ).trans (by norm_num)⟩)) Finset.univ
    have hq' : Test (fun _ : Ω => q a) 1 :=
      ⟨measurable_const,fun _ => (predict_test (tableWeight μ m θ a) ∅ hf).2 _⟩
    exact (hf.mul (ht.mul hq')).integrable μ
  simp only [tableBenefit, score, Finset.mul_sum]
  change (∑ a, benefit (tableWeight μ m θ a) ∅ f) =
    ∫ σ, ∑ a, f σ * (tableDensity m θ a σ * q a) ∂μ
  rw [integral_finsetSum _ (fun a _ => h a)]
  refine Finset.sum_congr rfl (fun a _ => (he a).trans ?_)
  apply integral_congr_ae
  exact ae_of_all _ (fun σ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
