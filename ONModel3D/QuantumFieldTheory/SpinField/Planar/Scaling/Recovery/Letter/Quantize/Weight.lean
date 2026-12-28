module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Bin
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes

/-! The true density of a randomly located Gaussian signal and
its uniform tail on bounded sets of signals. The location variable
will specify the independent public heights inside the tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory StatisticalMechanics.FixedCenter.Five

variable {E I : Type} [MeasurableSpace E] [Fintype I]
    (π : Measure E) [IsProbabilityMeasure π] {F : E → I → ℝ}
local notation "Y" => (I → ℝ)

def weight (F : E → I → ℝ) (p : E × Y) := Heat.pdf 1 (F p.1) p.2

omit [MeasurableSpace E] in
theorem positive (F : E → I → ℝ) (p : E × Y) : 0 < weight F p :=
  Heat.pdf_pos one_pos _ _

theorem integrable_weight (hF : Measurable F) :
    Integrable (weight F) (π.prod volume) := by
  unfold weight
  simpa only [one_mul] using Heat.integrable_posterior_density π hF one_pos
    (f := fun _ => 1) measurable_const (integrable_const _)

omit [IsProbabilityMeasure π] in
theorem transform (hF : Measurable F) {g : E × Y → ℝ} (hg : Measurable g) :
    (∫ p, weight F p * g p ∂π.prod volume) =
      ∫ u, g (u.1, F u.1 + u.2) ∂π.prod (Heat.noise I) := by
  have hh := measurable_fst.prodMk (Heat.measurable_read hF 1)
  have h : (∫ p, weight F p * g p ∂π.prod volume) =
      ∫ u, g (u.1,Heat.read F 1 u) ∂π.prod (Heat.noise I) := by
    rw [← integral_map hh.aemeasurable hg.aestronglyMeasurable,
      Heat.joint_density _ hF one_pos,integral_withDensity_eq_integral_toReal_smul
        (Heat.measurable_pdf hF 1).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [weight,ENNReal.toReal_ofReal (Heat.pdf_nonneg _ _ _),smul_eq_mul]
  simpa only [Heat.read,one_smul] using h

theorem total (hF : Measurable F) : (∫ p, weight F p ∂π.prod volume) = 1 := by
  simpa using transform π hF (g := fun _ => 1) measurable_const

def outside (I : Type) [Fintype I] (R : ℝ) : Set (I → ℝ) := {y | R < ‖y‖}

theorem measurable_outside (I : Type) [Fintype I] (R : ℝ) :
    MeasurableSet (outside I R) :=
  measurableSet_lt measurable_const measurable_id.norm

def tail (F : E → I → ℝ) (R : ℝ) :=
  (Prod.snd ⁻¹' outside I R).indicator (weight F)

theorem integrable_tail (hF : Measurable F) (R : ℝ) :
    Integrable (tail F R) (π.prod volume) :=
  (integrable_weight π hF).indicator (measurable_snd (measurable_outside _ _))

def moment (I : Type) [Fintype I] := ∫ y, ‖y‖ ∂Heat.noise I

theorem moment_nonneg (I : Type) [Fintype I] : 0 ≤ moment I :=
  integral_nonneg fun _ => norm_nonneg _

theorem tail_le {M K : ℝ} (hF : Measurable F) (hb : ∀ e, ‖F e‖ ≤ M) (hk : 0 < K) :
    (∫ p, tail F (M + K) p ∂π.prod volume) ≤ moment I / K := by
  let g : E × Y → ℝ := (Prod.snd ⁻¹' outside I (M+K)).indicator 1
  have hg : Measurable g := measurable_one.indicator
    (measurable_snd (measurable_outside _ _))
  have he (p : E × Y) : tail F (M+K) p = weight F p * g p := by
    simp only [tail,g,Set.indicator]
    split <;> simp
  simp_rw [he]
  rw [transform π hF hg]
  have hi := (((Heat.integrable_noise I).norm.comp_snd π).div_const K)
  refine (integral_mono_of_nonneg ?_ hi ?_).trans_eq ?_
  · refine .of_forall fun u => ?_
    simp only [g,Set.indicator]
    split <;> simp
  · refine .of_forall fun u => ?_
    change g (u.1,F u.1 + u.2) ≤ ‖u.2‖ / K
    simp only [g,Set.indicator,Set.mem_preimage,outside,Set.mem_ofPred_eq,Pi.one_apply]
    split
    · rename_i hu
      rw [le_div_iff₀ hk,one_mul]
      linarith only [hu,norm_add_le (F u.1) u.2,hb u.1]
    exact div_nonneg (norm_nonneg _) hk.le
  rw [integral_div]
  simp only [id_eq,integral_fun_snd,probReal_univ,one_smul,moment]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
end
