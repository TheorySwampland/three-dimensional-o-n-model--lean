module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Decay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! After removing the principal channel, a local expansion with integrable remaining channels has an integrable remainder in a punctured ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (LocalExpansion)
open scoped Topology

theorem puncture_measurable (ε : ℝ) : MeasurableSet (puncture ε) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

theorem puncture_subset {ε δ : ℝ} (h : ε ≤ δ) : puncture ε ⊆ puncture δ :=
  fun _ hx => ⟨hx.1,hx.2.trans_le h⟩

theorem puncture_ne {ε : ℝ} : puncture ε ⊆ {x : Vector | x ≠ 0} :=
  fun _ hx => norm_pos_iff.mp hx.1

theorem puncture_finite (ε : ℝ) : volume (puncture ε) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (show puncture ε ⊆ Metric.ball 0 ε from fun x hx => ?_))
    (measure_ball_lt_top)
  simpa only [Metric.mem_ball,dist_zero_right] using hx.2

variable {α X E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : α → Type} [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    {A : Set X} {F : X → Vector → E} {L : ∀ i, X → U i →L[ℝ] E} {Z : ∀ i, Vector → U i}

theorem regular_remainder (h : LocalExpansion A F L Z) {x : X} (hx : x ∈ A) (a : α)
    (hz : ∀ i, i ≠ a → IntegrableOn (Z i) (puncture 1)) :
    ∃ ε > 0, IntegrableOn (fun z => F x z - L a x (Z a z)) (puncture ε) := by
  classical
  obtain ⟨δ,C,hδ,_,h₀⟩ := h.local_bound
  obtain ⟨hf,hb⟩ := h₀ x hx
  let ε := min δ 1
  have he : puncture ε ⊆ puncture δ := puncture_subset (min_le_left _ _)
  have hc : ContinuousOn (fun z => F x z - ∑ i, L i x (Z i z)) (puncture δ) :=
    hf.sub (continuousOn_finsetSum _ fun i _ =>
      (L i x).continuous.comp_continuousOn ((h.continuous i).mono puncture_ne))
  have hi : IntegrableOn (fun z => F x z - ∑ i, L i x (Z i z)) (puncture ε) :=
    IntegrableOn.of_bound (puncture_finite ε) ((hc.mono he).aestronglyMeasurable
      (puncture_measurable ε)) C (ae_restrict_of_forall_mem (puncture_measurable ε)
        fun z hh => hb z (he hh).1 (he hh).2)
  have hu : IntegrableOn (fun z => ∑ i ∈ univ.erase a, L i x (Z i z)) (puncture ε) :=
    integrable_finsetSum _ fun i h' => (L i x).integrable_comp
      ((hz i (mem_erase.mp h').1).mono_set (puncture_subset (min_le_right _ _)))
  refine ⟨ε,lt_min hδ one_pos,?_⟩
  have hv := hi.add hu
  simp only [sum_erase_eq_sub (mem_univ a),Pi.add_def,sub_add_sub_cancel] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
