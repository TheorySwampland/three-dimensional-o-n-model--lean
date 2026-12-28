module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Chart

/-! # A fixed integration window after recentering at the chosen spectator -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

def window (n : ℕ) (R d : ℝ) : Set (Space n) := {q | ‖q.1‖ ≤ R ∧ radius q.2 ≤ d}

def moving (k : Fin n) (t : Spacing) (R d : ℝ) : Set (Config 2 (n+1)) :=
  {Y | ‖Fin.tail Y‖ ≤ R ∧ radius (Y 0 - Y k.succ) ≤ t.val * d}

theorem measurable_moving (k : Fin n) (t : Spacing) (R d : ℝ) :
    MeasurableSet (moving k t R d) := by
  have hh : Measurable (fun Y : Config 2 (n+1) => Fin.tail Y) :=
    Measurable.of_eval fun i => measurable_pi_apply i.succ
  exact (measurableSet_le hh.norm measurable_const).inter
    (measurableSet_le (Geometry.continuous_radius.measurable.comp
      ((measurable_pi_apply 0).sub (measurable_pi_apply k.succ))) measurable_const)

theorem window_compact (n : ℕ) (R d : ℝ) : IsCompact (window n R d) := by
  have hc : IsClosed (window n R d) := (isClosed_le continuous_fst.norm continuous_const).inter
    (isClosed_le (Geometry.continuous_radius.comp continuous_snd) continuous_const)
  refine ((isCompact_closedBall (0 : Config 2 n) R).prod
    (isCompact_closedBall (0 : Point 2) d)).of_isClosed_subset hc ?_
  intro q hq
  simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
  exact ⟨hq.1, (Collision.norm_le_radius _).trans hq.2⟩

theorem chart_mem (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) (q : Space n) :
    chart k t j s q ∈ moving k t R d ↔ q ∈ window n R d := by
  have he : Fin.tail (chart k t j s q) = q.1 := Fin.tail_cons _ _
  simp only [moving, window, Set.mem_ofPred_eq, he, offset, mul_le_mul_iff_right₀ t.property]

theorem transfer {k : Fin n} {t : Spacing} {F : Config 2 (n+1) → ℝ}
    (hF : IntegrableOn F (moving k t R d)) (j : Fin 3) (s : Bool) :
    IntegrableOn (F ∘ chart k t j s) (window n R d) ∧
      (∫ q in window n R d, F (chart k t j s q)) =
        (t.val^3)⁻¹ * ∫ Y in moving k t R d, F Y := by
  let E := moving k t R d
  let L := window n R d
  let φ := chart k t j s
  have hφ := chart_preserving k t j s
  have hE := measurable_moving k t R d
  have hL := (window_compact n R d).measurableSet
  have he : (E.indicator F ∘ φ) = L.indicator (F ∘ φ) := by
    funext q
    rw [Function.comp_apply]
    have hx : φ q ∈ E ↔ q ∈ L := chart_mem k t j s q
    by_cases hq : q ∈ L
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hx.mpr hq)]; rfl
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hx.mp hq)]
  have hi : Integrable (E.indicator F) (jac t • volume) :=
    (hF.integrable_indicator hE).smul_measure ENNReal.ofReal_ne_top
  constructor
  · apply (integrable_indicator_iff hL).mp
    rw [← he]
    exact (hφ.integrable_comp hi.aestronglyMeasurable).mpr hi
  · have hmap := integral_map hφ.measurable.aemeasurable
      (hφ.map_eq.symm ▸ hi.aestronglyMeasurable :
        AEStronglyMeasurable (E.indicator F) (Measure.map φ volume))
    rw [hφ.map_eq, integral_smul_measure, jac, ENNReal.toReal_ofReal
      (inv_nonneg.mpr (pow_nonneg t.property.le _)), smul_eq_mul,
      integral_indicator hE] at hmap
    rw [← integral_indicator hL, hmap]
    exact integral_congr_ae (ae_of_all _ fun q => congrFun he.symm q)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
