module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Test
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.Disintegration

/-! Angular marginals for os/vector/patch.md, line 56. Replacing the
observed coordinates before integrating over the full product retains
only the complementary coordinates of the integration variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (put read read_put put_put continuous_read circle_integral_congr)

variable {B D : Finset Site}

def marginal (g : B ⊆ D) (p : C(↥D → Circle,ℝ)) (z : ↥B → Circle) : ℝ :=
  ∫ w, p (put g w z) ∂XY.product (↥D)

theorem continuous_put_param {X : Type*} [TopologicalSpace X] (g : B ⊆ D)
    {u : X → ↥D → Circle} {v : X → ↥B → Circle} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => put g (u x) (v x)) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val ∈ B
  · simp only [put, dite_eq_left hi]
    exact (continuous_apply _).comp hv
  · simp only [put, dite_eq_right hi]
    exact (continuous_apply _).comp hu

theorem marginal_pos (g : B ⊆ D) {p : C(↥D → Circle,ℝ)} (hp : ∀ w, 0 < p w)
    (z : ↥B → Circle) : 0 < marginal g p z := by
  have hc : Continuous (fun w => p (put g w z)) :=
    p.continuous.comp (continuous_put_param g continuous_id continuous_const)
  rw [marginal, integral_pos_iff_support_of_nonneg (fun _ => (hp _).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support (fun w => p (put g w z)))
      (fun _ => (hp _).ne'), measure_univ]
  exact zero_lt_one

theorem continuous_marginal_param {X : Type*} [TopologicalSpace X] (g : B ⊆ D)
    {p : X → C(↥D → Circle,ℝ)} (hp : Continuous p) :
    Continuous (fun q : X × (↥B → Circle) => marginal g (p q.1) q.2) := by
  have hc : Continuous (fun q : (X × (↥B → Circle)) × (↥D → Circle) =>
      p q.1.1 (put g q.2 q.1.2)) :=
    (hp.comp (continuous_fst.comp continuous_fst)).eval
      (continuous_put_param g continuous_snd (continuous_snd.comp continuous_fst))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun q : X × (↥B → Circle) => fun w => p q.1 (put g w q.2))
    isCompact_univ hc.continuousOn (fun _ w _ hw => (hw (Set.mem_univ w)).elim))

theorem integral_marginal (g : B ⊆ D) (p : C(↥D → Circle,ℝ)) (F : C(↥B → Circle,ℝ)) :
    (∫ z, F z * marginal g p z ∂XY.product (↥B)) =
      ∫ w, F (read g w) * p w ∂XY.product (↥D) := by
  have hc : Continuous (fun q : (↥B → Circle) × (↥D → Circle) => F q.1 * p (put g q.2 q.1)) :=
    (F.continuous.comp continuous_fst).mul
      (p.continuous.comp (continuous_put_param g continuous_snd continuous_fst))
  simp only [marginal, ← integral_const_mul]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hf : Continuous (fun w => ∫ z, F z * p (put g w z) ∂XY.product (↥B)) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := fun w z => F z * p (put g w z)) isCompact_univ (hc.comp continuous_swap).continuousOn
      (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  refine circle_integral_congr g hf
    ((F.continuous.comp (continuous_read g)).mul p.continuous) fun w => ?_
  simp only [put_put, read_put, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
