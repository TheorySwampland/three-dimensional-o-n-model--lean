module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Clock

/-! Compare the discrete shells of the cone with a continuous potential at the terminal vertex. The unmarked terminal vertices are covered by a plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Bridge Threshold
open Height.Wave (Space)
open scoped Topology ENNReal InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v m t : ℕ}
  {f w : Space → ℝ} {b y : ↥S.box} {r : ↥S.box → ℝ} {V c : ℝ} {e : Space}

namespace Arrival

/-- One shell of the cone in the direction `e`, at the terminal vertex. -/
def wedge (S : Arrival) (v : ℕ) (c : ℝ) (t : ℕ) (e : Space) (b : ↥S.box) : Finset ↥S.box :=
  Finset.univ.filter fun y =>
    (2:ℝ)^(v-t) ≤ ‖Height.point y.val - Height.point b.val‖ ∧
    ‖Height.point y.val - Height.point b.val‖ < 2*(2:ℝ)^(v-t) ∧
    c*(2:ℝ)^(v-t) < ⟪e,Height.point y.val - Height.point b.val⟫_ℝ

def toll (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ) (m : ℕ)
    (e : Space) (b : ↥S.box) (r : ↥S.box → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (m+1), V * Marked.unitTime (S.wedge v c t e b) (Layer.unit ν v t) r

def ends (S : Arrival) (v : ℕ) : Finset ↥S.box :=
  Finset.univ.filter fun b => ‖place v S.o b.val‖ ≤ 4

def survive (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ)
    (m : ℕ) (e : Space) : ℝ≥0∞ :=
  ∑ b ∈ S.ends v, Marked.total S.graph S.q S.a b fun r =>
    ENNReal.ofReal (Real.exp (-S.toll ν v V c m e b r))

theorem measurable_toll (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (V c : ℝ) (m : ℕ) (e : Space) (b : ↥S.box) : Measurable (S.toll ν v V c m e b) :=
  Finset.measurable_sum _ fun _ _ => (Marked.measurable_unitTime _ _).const_mul _

/-- Every point charged by the potential lies in a shell with at least the same rate. -/
def Covered (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ)
    (m : ℕ) (e : Space) (w : Space → ℝ) : Prop :=
  ∀ b y : ↥S.box, w (place v b.val y.val) ≠ 0 → ∃ t ≤ m, y ∈ S.wedge v c t e b ∧
    w (place v b.val y.val) ≤ V * boxSum ν (2^v) / boxSum ν (2^(v-t))

theorem Covered.clock_le (h : S.Covered ν v V c m e w) (hν : IsFreeBoundaryState betaChi ν)
    (hV : 0 ≤ V) (hr : r ≤ 1) (b : ↥S.box) : S.clock ν v w b r ≤ S.toll ν v V c m e b r := by
  have ha : 0 < ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v) :=
    mul_pos (by positivity) (Qualification.amplitude_pos hν _)
  have hs (y : ↥S.box) : 0 ≤ 1 - r y := sub_nonneg.mpr (hr y)
  have hu (t : ℕ) := Layer.unit_pos hν v t
  have he : S.toll ν v V c m e b r = ∑ y : ↥S.box, ∑ t ∈ Finset.range (m+1),
      if y ∈ S.wedge v c t e b then V/Layer.unit ν v t * (1-r y) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum,Marked.unitTime,Marked.stay]
    ring
  rw [he,clock,Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hn (t : ℕ) : 0 ≤ (if y ∈ S.wedge v c t e b then V/Layer.unit ν v t * (1-r y) else 0) := by
    split
    · exact mul_nonneg (div_nonneg hV (hu t).le) (hs y)
    exact le_rfl
  by_cases hz : w (place v b.val y.val) = 0
  · rw [hz,zero_mul,zero_div]
    exact Finset.sum_nonneg fun t _ => hn t
  obtain ⟨t,ht,hy,hw⟩ := h b y hz
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => hn t) (Finset.mem_range.mpr (by omega : t < m+1)))
  rw [ite_eq_left hy,div_le_iff₀ ha]
  have hb : V/Layer.unit ν v t * (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)) =
      V * boxSum ν (2^v) / boxSum ν (2^(v-t)) := by
    have h₁ := boxSum_pos hν (2^v)
    have h₂ := boxSum_pos hν (2^(v-t))
    have h₃ := Qualification.amplitude_pos hν (2^v)
    rw [Layer.unit]
    field_simp
  rw [mul_right_comm,hb]
  exact mul_le_mul_of_nonneg_right hw (hs y)

theorem Ready.survive_le (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V)
    (hw : ∀ x, 0 ≤ w x) (hc : S.Covered ν v V c m e w) :
    S.survive ν v V c m e ≤
      ENNReal.ofReal ((∫ t, Real.exp (-t) ∂S.law ν v (plateau 4) w) * S.row v) := by
  have hF : Continuous fun t : ℝ => Real.exp (-t) := by fun_prop
  have hn (b : ↥S.box) : 0 ≤ ∫ t, Real.exp (-S.clock ν v w b (t 0)) ∂Marked.law S.graph S.q S.a b :=
    integral_nonneg fun t => (Real.exp_pos _).le
  rw [(h.law_integral hν (fun x => (plateau_mem 4 x).1) hw hF).2,div_mul_cancel₀ _ h.row_pos.ne',
    ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (plateau_mem ..).1 (hn b))]
  refine (Finset.sum_le_sum fun b hb => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S.ends v)) fun _ _ _ => zero_le)
  rw [plateau_one (Finset.mem_filter.mp hb).2,one_mul,
    Marked.law_total _ _ _ _ (show Measurable fun r => ENNReal.ofReal
      (Real.exp (-S.toll ν v V c m e b r)) from (measurable_toll S ν v V c m e b).neg.exp.ennreal_ofReal),
    ofReal_integral_eq_lintegral_ofReal (h.integrable_clock hν hw hF b)
      (.of_forall fun t => (Real.exp_pos _).le)]
  refine lintegral_mono_ae ((h.bound b).mono fun t ht => ENNReal.ofReal_le_ofReal ?_)
  exact Real.exp_le_exp.mpr (neg_le_neg (hc.clock_le hν hV ht.2 b))

end Arrival

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
