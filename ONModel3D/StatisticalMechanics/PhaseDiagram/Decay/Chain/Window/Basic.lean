module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Newton

/-! A scalar test window, its total sample weight, and its Newton potential
at a point off the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L : ℕ} {φ ψ : Space → ℝ} {p : Space}

open Metric Set

def Window (L : ℕ) (φ : Space → ℝ) :=
  Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball 0 L

theorem Window.mass (h : Window L φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in atTop, ((sample R L φ).sum fun _ r => |r|) ≤ B := by
  let d := Piece.wave true L φ
  have h1 : ∀ e ∈ [d], e.Regular := fun e he => by rw [List.mem_singleton.mp he]; exact h
  obtain ⟨_,C,h2⟩ := exists_size h1
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,(eventually_ge_atTop 1).mono fun R hR =>
    (h2 R hR d List.mem_cons_self).1.trans (le_max_right _ _)⟩

theorem Window.bound (h : Window L φ) : ∃ K : ℝ, 0 < K ∧ ∀ x, |φ x| ≤ K := by
  obtain ⟨K,hK⟩ := h.2.1.exists_bound_of_continuous h.1
  exact ⟨max 1 K,lt_max_of_lt_left one_pos,fun x => (hK x).trans (le_max_right _ _)⟩

theorem Window.mul (h : Window L φ) (hψ : Continuous ψ) : Window L (fun y => φ y * ψ y) :=
  ⟨h.1.mul hψ,h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩

def sampleMass (L R : ℕ) (φ : Space → ℝ) := ∑ x ∈ box (L*R), φ (point R x) / (R:ℝ)^3

theorem Window.limit (h : Window L φ) :
    Tendsto (fun R => sampleMass L R φ) atTop (𝓝 (∫ x, φ x)) := by
  obtain ⟨M,_,hM⟩ := h.bound
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have h1 (y x : Space) (hx : (L:ℝ) ≤ ‖x‖) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => not_lt.mpr hx (mem_ball_zero_iff.mp (h.2.2 h'))
  have h2 := Tensor.family_sum (F := fun _ x => φ x) (h.1.comp continuous_snd)
    (fun _ => hM) h1 (Y := {0}) isCompact_singleton (I := fun _ => ∫ x, φ x)
    continuous_const (fun _ _ => rfl) (half_pos hη)
  filter_upwards [h2,eventually_ge_atTop 1] with R h3 hR
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  rw [Real.dist_eq,sampleMass,← Finset.sum_div,div_sub' (pow_pos hr 3).ne',abs_div,
    abs_of_pos (pow_pos hr 3),div_lt_iff₀ (pow_pos hr 3)]
  have h4 := h3 0 (mem_singleton _)
  exact h4.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) (pow_pos hr _))

theorem Window.kernel (h : Window L φ) (hp : p ∉ tsupport φ) :
    Window L (fun y => φ y * ‖y - p‖⁻¹) := by
  have h1 : Continuous fun y => φ y * ‖y - p‖⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = p
    · subst y
      refine (continuousAt_const : ContinuousAt (fun _ : Space => (0:ℝ)) p).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with y hy
      simp only [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from hy),zero_mul]
    · exact h.1.continuousAt.mul ((continuousAt_id.sub continuousAt_const).norm.inv₀
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))
  exact ⟨h1,h.2.1.mul_right,tsupport_mul_subset_left.trans h.2.2⟩

theorem Window.potential (h : Window L φ) (hp : p ∉ tsupport φ) :
    Tendsto (fun R => ∑ x ∈ box (L*R),
      φ (point R x) / (R:ℝ)^3 * ‖point R x - p‖⁻¹) atTop (𝓝 (newton φ p)) := by
  have ht := (h.kernel hp).limit
  have he : (∫ x, φ x * ‖x - p‖⁻¹) = newton φ p :=
    integral_congr_ae (.of_forall fun x => by dsimp only; rw [norm_sub_rev])
  rw [he] at ht
  refine ht.congr fun R => Finset.sum_congr rfl fun x _ => ?_
  ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
