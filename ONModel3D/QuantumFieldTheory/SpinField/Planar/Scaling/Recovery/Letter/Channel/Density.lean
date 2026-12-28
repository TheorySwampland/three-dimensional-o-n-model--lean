module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Compare

/-! Integrate the exploration score in the coordinates of a true
Gaussian experiment with a public choice of table. The variables
for the table may include arbitrary independent random heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Posterior Root.Block
open StatisticalMechanics.FixedCenter.Five
open Gap.Report (Test)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {I E : Type} [Fintype I] [MeasurableSpace E] (c : Site) (L : ℕ) (v : Site)
    (π : Measure E) [IsProbabilityMeasure π] (T : E → I × Fin 2 → Observable)
    (hT : ∀ e i, Measurable (T e i))
    (hm : ∀ i, Measurable fun p : E × Ω => T p.1 i p.2)
local notation "Y" => (I × Fin 2 → ℝ)

def cost (p : E × Y) : ℝ :=
  ∫ σ, Heat.pdf 1 (table (T p.1) σ) p.2 * mark c L (T p.1) (hT p.1) p.2 v σ
    ∂(free c L v).toMeasure

include hm

theorem cost_eq :
    Integrable (cost c L v T hT) (π.prod volume) ∧
    (∫ p, cost c L v T hT p ∂π.prod volume) =
      ∫ σ, ∫ p, mark c L (T p.1) (hT p.1) (output (T p.1) (σ,p.2)) v σ
        ∂π.prod (Grid.noise I) ∂(free c L v).toMeasure := by
  let μ := (free c L v).toMeasure
  let W (u : Ω × E) := table (T u.2) u.1
  let M (p : (Ω × E) × Y) := mark c L (T p.1.2) (hT p.1.2) p.2 v p.1.1
  let G (p : (Ω × E) × Y) := Heat.pdf 1 (W p.1) p.2 * M p
  have hw : Measurable W := Measurable.of_eval fun i => (hm i).comp measurable_swap
  have hM : Test M 1 := by
    refine ⟨measurable_mark c L v (R := fun p : (Ω × E) × Y => T p.1.2)
      (fun p => hT p.1.2) (fun i => (hm i).comp
        (measurable_fst.fst.snd.prodMk measurable_snd)) measurable_snd measurable_fst.fst,?_⟩
    intro p
    exact (mark_test c L (T p.1.2) (hT p.1.2) p.2 v).2 _
  let H (p : (Ω × E) × Y) := (p.1,Heat.read W 1 p)
  have hh : Measurable H := measurable_fst.prodMk (Heat.measurable_read hw 1)
  have hi := (hM.comp hh).integrable ((μ.prod π).prod (Heat.noise (I × Fin 2)))
  have hg : Integrable G ((μ.prod π).prod volume) := by
    simpa only [G,mul_comm (Heat.pdf _ _ _)] using
      Heat.integrable_posterior_density (μ.prod π) hw one_pos hM.1 hi
  have he : (∫ p, M (H p) ∂(μ.prod π).prod (Heat.noise (I × Fin 2))) =
      ∫ p, G p ∂(μ.prod π).prod volume := by
    rw [← integral_map hh.aemeasurable hM.1.aestronglyMeasurable]
    unfold H
    rw [Heat.joint_density _ hw one_pos,integral_withDensity_eq_integral_toReal_smul
      (Heat.measurable_pdf hw 1).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [G,ENNReal.toReal_ofReal (Heat.pdf_nonneg _ _ _),smul_eq_mul]
  have hp := (measurePreserving_prodAssoc μ π (volume : Measure Y)).symm _
  have hn := (measurePreserving_prodAssoc μ π (Heat.noise (I × Fin 2))).symm _
  have hg' := hp.integrable_comp_of_integrable hg
  have hi' := hn.integrable_comp_of_integrable hi
  refine ⟨hg'.integral_prod_right,?_⟩
  refine (integral_prod_symm _ hg').symm.trans ?_
  refine (hp.integral_comp' G).trans (he.symm.trans ?_)
  refine (hn.integral_comp' (M ∘ H)).symm.trans ((integral_prod _ hi').trans ?_)
  simp only [Function.comp_apply,H,Heat.read,
    one_smul,M,W,Grid.noise,Heat.noise,μ]
  rfl

theorem cost_le {ξ : ℝ} (hξ : 0 ≤ ξ)
    (h : ∀ J ∈ pinsets v, (∫ e, meanGap c L (T e) (hT e) v J ∂π) ≤ ξ) :
    (∫ p, cost c L v T hT p ∂π.prod volume) ≤ pinCost * ξ :=
  (cost_eq c L v π T hT hm).2.trans_le (mean_mark c L π T hT hm v hξ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end
