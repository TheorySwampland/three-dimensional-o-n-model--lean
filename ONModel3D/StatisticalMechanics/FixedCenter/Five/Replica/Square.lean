module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Least
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Two replicas at a shared reading pay twice the squared posterior prediction
error. Work coordinate by coordinate to keep the exact factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {v : (ι → ℝ) → ℝ} {G : ℝ}

private theorem sub_square {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun x => (f x)^2) P)
    (hg : Integrable (fun x => (g x)^2) P) (hp : Integrable (fun x => f x * g x) P) :
    (∫ x, (f x - g x)^2 ∂P) =
      (∫ x, (f x)^2 ∂P) - 2 * (∫ x, f x * g x ∂P) + (∫ x, (g x)^2 ∂P) := by
  simp only [sub_sq, mul_assoc]
  erw [integral_add (hf.sub (hp.const_mul 2)) hg, integral_sub hf (hp.const_mul 2),
    integral_const_mul]

theorem mean_product_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hG : ∀ x, |v x| ≤ G) (hσ : 0 < σ) :
    (∫ u, v u.1 * (∫ x, v x ∂post μ id σ (read id σ u)) ∂μ.prod (noise ι)) =
      ∫ u, (∫ x, v x ∂post μ id σ (read id σ u))^2 ∂μ.prod (noise ι) := by
  let M (z : E) := ∫ x, v x ∂post μ id σ z
  let F (p : E × E) := v p.1 * M p.2
  have hi := bounded_integrable μ hv hG
  have hm : Measurable M := (continuous_mean μ hi hσ).measurable
  have hF : Measurable F := (hv.comp measurable_fst).mul (hm.comp measurable_snd)
  have hj : Integrable (fun u => F (u.1, read id σ u)) (μ.prod (noise ι)) :=
    (integrable_mean_direct hi hv hG hσ).comp_measurable
      (measurable_fst.prodMk (measurable_read measurable_id _))
  refine (integral_read_eq_integral_post measurable_id hσ hF hj).trans ?_
  rw [observed, integral_map (measurable_read measurable_id σ).aemeasurable
    (integrable_integral_post measurable_id hσ hF hj).aestronglyMeasurable]
  simp only [F, M, integral_mul_const, sq]

theorem direct_square_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hG : ∀ x, |v x| ≤ G) (hσ : 0 < σ) :
    (∫ u, (v u.1 - ∫ x, v x ∂post μ id σ (read id σ u))^2 ∂μ.prod (noise ι)) =
      (∫ x, (v x)^2 ∂μ) -
        ∫ u, v u.1 * (∫ x, v x ∂post μ id σ (read id σ u)) ∂μ.prod (noise ι) := by
  let f := fun u : E × E => v u.1
  let g := fun u : E × E => ∫ x, v x ∂post μ id σ (read id σ u)
  have hi := bounded_integrable μ hv hG
  have hm : Measurable g := (continuous_mean μ hi hσ).measurable.comp
    (measurable_read measurable_id _)
  have hf : Integrable (fun x => (v x)^2) μ := by
    simp only [sq]
    exact hi.mul_bdd (c := G) hi.aestronglyMeasurable (ae_of_all _ fun x => hG x)
  have hg : Integrable (fun u => (g u)^2) (μ.prod (noise ι)) := by
    have hb : ∀ᵐ u ∂μ.prod (noise ι), ‖g u‖ ≤ G :=
      ae_of_all _ fun u => mean_bound μ hG hσ _
    have hi' := (integrable_const G).mono' hm.aestronglyMeasurable hb
    simp only [sq]
    exact hi'.mul_bdd hm.aestronglyMeasurable hb
  have hp : Integrable (fun u => f u * g u) (μ.prod (noise ι)) :=
    (hi.comp_fst _).mul_bdd (c := G) hm.aestronglyMeasurable
      (ae_of_all _ fun u => mean_bound μ hG hσ _)
  have he := sub_square (f := f) (g := g) (hf.comp_fst (noise ι)) hg hp
  simp only [f, g] at he
  rw [integral_fun_fst (fun x => (v x)^2), probReal_univ, one_smul] at he
  linarith only [he, mean_product_eq μ hv hG hσ]

theorem replica_square_eq (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (j : κ) (hv : Measurable v) (hG : ∀ x, |v x| ≤ G) :
    (∫ u, (v (replica u.1 (some j)) - v (replica u.1 none))^2 ∂law μ b σ) =
      2 * ∫ u, (v u.1 - ∫ x, v x ∂post μ id (scale b σ (some j))
        (read id (scale b σ (some j)) u))^2 ∂μ.prod (noise ι) := by
  have hi := bounded_integrable μ hv hG
  have hf : Integrable (fun x => (v x)^2) μ := by
    simp only [sq]
    exact hi.mul_bdd (c := G) hi.aestronglyMeasurable (ae_of_all _ fun x => hG x)
  have hp := integrable_pair b hσ (some j) hi hv hG
  have he := sub_square (f := fun u : Sample κ ι => v (replica u.1 none))
    (g := fun u => v (replica u.1 (some j)))
    (integrable_replica b hσ none hf) (integrable_replica b hσ (some j) hf) hp
  rw [integral_replica b hσ none hf.aestronglyMeasurable,
    integral_replica b hσ (some j) hf.aestronglyMeasurable, integral_pair b hσ j hi hv hG] at he
  have hswap (a b : ℝ) : (a - b)^2 = (b - a)^2 := by ring
  simp only [hswap (v (replica _ (some j))) (v (replica _ none))]
  rw [direct_square_eq μ hv hG (scale_pos b hσ (some j))]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
