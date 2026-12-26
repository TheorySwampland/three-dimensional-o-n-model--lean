module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Product
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
public import Mathlib.MeasureTheory.Integral.Prod

/-! Independence turns the integral of the ordered rotations into
the ordered product of their one-plane integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

def fieldLaw (N : ℕ+) (v : ℝ≥0) : Measure (Field N) :=
  Measure.pi fun _ => gaussianReal 0 v

instance probability_fieldLaw (N : ℕ+) (v : ℝ≥0) : IsProbabilityMeasure (fieldLaw N v) := by
  unfold fieldLaw
  infer_instance

theorem sample_integrable (hR : IsType R) (L : ℕ+) (v : ℝ≥0) (l : List (Axis N)) :
    Integrable (fun a => act R (representative L l a)) (fieldLaw N v) :=
  Integrable.of_bound ((continuous_act hR).comp
    (continuous_representative L l)).aestronglyMeasurable 1 (ae_of_all _ fun _ => act_norm hR _)

theorem total (hR : IsType R) (L : ℕ+) (v : ℝ≥0) {l : List (Axis N)} (hl : l.Nodup) :
    (∫ a, act R (representative L l a) ∂fieldLaw N v) = product R L v l 1 := by
  induction l with
  | nil => simp [representative, product, act_one]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    let μ := gaussianReal 0 v
    have hu : MeasurePreserving (fun p : Field N × ℝ => Function.update p.1 i p.2)
        ((fieldLaw N v).prod μ) (fieldLaw N v) := Stiffness.Mark.measurePreserving_update μ i
    have hg := sample_integrable hR L v (i :: l)
    have he := integral_map (μ := (fieldLaw N v).prod μ) hu.measurable.aemeasurable
      (f := fun a => act R (representative L (i :: l) a))
      (by rw [hu.map_eq]; exact hg.aestronglyMeasurable)
    rw [hu.map_eq, integral_prod (fun x : Field N × ℝ =>
      act R (representative L (i :: l) (Function.update x.1 i x.2)))
      (hu.integrable_comp_of_integrable hg)] at he
    rw [he, product_cons, ← ih hl, ← integral_left (sample_integrable hR L v l)]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [average, ← integral_right (wave_integrable hR L v i 1)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [representative_cons, representative_update L hi, Function.update_self, act_mul, one_mul]
    rfl

theorem integral_turn (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (x : Carrier d) :
    (∫ a, R (turn L a) x ∂law N r ρ) = product R L ((r:ℝ)/ρ).toNNReal (order N) 1 x := by
  rw [← total hR _ _ (order_nodup N), ContinuousLinearMap.integral_apply (sample_integrable hR _ _ _)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
