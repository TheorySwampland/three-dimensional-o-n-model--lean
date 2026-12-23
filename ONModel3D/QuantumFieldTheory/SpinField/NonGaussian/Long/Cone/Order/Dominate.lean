module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Shrink

/-! Domination of a weak end. Outside the far sites and the sites with an unusually large leg from the weak end, the last mark before the weak end is bounded by the last mark before a local window and by the local leg to the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

namespace Medium
variable (M : Medium) {σ : M.I → ℝ≥0∞} {κ φ : Space → ℝ} {s : ℝ} {K : ℝ≥0∞} {r : M.I → ℝ} {u y : M.I}

/-- The leg from the weight σ to y in the unit of volume. -/
def pull (σ : M.I → ℝ≥0∞) (y : M.I) : ℝ≥0∞ := ∑ a, σ a * ENNReal.ofReal (M.reach M.q a y)

/-- The mark at y between the weight σ and the window κ in the unit of time. -/
def drag (σ : M.I → ℝ≥0∞) (κ : Space → ℝ) (y : M.I) : ℝ≥0∞ :=
  ∑ a, σ a * ENNReal.ofReal (M.ahead κ M.q a y)

/-- The sites of a ball with a large leg or a large mark from the weight σ. -/
def heavy (σ : M.I → ℝ≥0∞) (κ : Space → ℝ) (s : ℝ) (K : ℝ≥0∞) : Set M.I :=
  {y | ‖M.place y‖ ≤ s ∧ (K < M.pull σ y ∨ K < M.drag σ κ y)}

def dark (σ : M.I → ℝ≥0∞) (κ : Space → ℝ) (s : ℝ) (K : ℝ≥0∞) (φ : Space → ℝ) : M.I → ℝ≥0∞ :=
  (M.heavy σ κ s K).indicator (M.mark φ)

def light (σ : M.I → ℝ≥0∞) (κ : Space → ℝ) (s : ℝ) (K : ℝ≥0∞) (φ : Space → ℝ) : M.I → ℝ≥0∞ :=
  (M.heavy σ κ s K)ᶜ.indicator (M.mark φ)

theorem light_dark (φ : Space → ℝ) (y : M.I) :
    M.light σ κ s K φ y + M.dark σ κ s K φ y = M.mark φ y := by
  rw [light,dark,add_comm]
  exact congrFun (Set.indicator_self_add_compl (M.heavy σ κ s K) (M.mark φ)) y

theorem dark_le (φ : Space → ℝ) : M.dark σ κ s K φ ≤ M.mark φ :=
  Set.indicator_le_self' fun _ _ => zero_le

theorem light_le (φ : Space → ℝ) : M.light σ κ s K φ ≤ M.mark φ :=
  Set.indicator_le_self' fun _ _ => zero_le

theorem ahead_mono (hκ : ∀ x, 0 ≤ κ x) (hr : 0 ≤ r) (hq : r ≤ M.q) (a y : M.I) :
    M.ahead κ r a y ≤ M.ahead κ M.q a y := by
  refine div_le_div_of_nonneg_right ?_ M.time_pos.le
  rw [cross_single,cross_single]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pairResponse_mono _ hr hq ..) zero_le_two) (hκ _)

theorem mark_spot (hr : 0 ≤ r) (hκ : ∀ x, 0 ≤ κ x) (hφ : ∀ x, 0 ≤ φ x) (u y : M.I) :
    M.mark φ y * beat M.graph (M.spot κ) u y r =
      ENNReal.ofReal (φ (M.place y) / (M.volume^3 * M.unit) * M.ahead κ r u y) := by
  have hb : beat M.graph (M.spot κ) u y r =
      ENNReal.ofReal (1/(M.volume^2*M.unit)) * beat M.graph (M.raw κ) u y r := by
    simp only [beat,spot_eq,Finset.mul_sum,mul_assoc]
  have hV := M.volume_pos
  have hU := M.unit_pos
  rw [hb,mul_left_comm,M.mark_beat hr hκ hφ,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The last mark before the weight σ, dominated by local readings. -/
theorem beat_dominate (hr : 0 ≤ r) (hq : r ≤ M.q) (hκ : ∀ x, 0 ≤ κ x) (hφ : ∀ x, 0 ≤ φ x)
    (hp : 0 < M.one κ r y) (u : M.I) : M.mark φ y * beat M.graph σ u y r ≤
      ENNReal.ofReal (1/M.one κ r y) *
        (M.pull σ y * (M.mark φ y * beat M.graph (M.spot κ) u y r) +
          M.drag σ κ y * (M.spot φ y * ENNReal.ofReal (response M.graph r u y))) := by
  have hV := M.volume_pos
  have hU := M.unit_pos
  have hT := M.time_pos
  have hy := hφ (M.place y)
  rw [M.mark_spot hr hκ hφ,beat,pull,drag,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hA := M.ahead_nonneg hr hκ u y
  have hA' := M.ahead_nonneg M.nonneg hκ a y
  have hR := response_nonneg M.graph r u y
  have hR' := M.reach_nonneg M.q a y
  have h := M.dominate hr a u y hκ
  have h₁ : response M.graph r a y ≤ M.reach M.q a y / M.volume := by
    rw [reach,mul_div_cancel_left₀ _ hV.ne']
    exact response_mono _ hq ..
  have h₂ : cross M.graph r y (Pi.single a 1) (κ ∘ M.place) ≤ M.time * M.ahead κ M.q a y := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (M.ahead_mono hκ hr hq a y) hT.le)
    rw [ahead]
    field_simp
  have h₃ := h.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hT.le hA))
    (mul_le_mul_of_nonneg_right h₂ hR))
  have hP : 0 ≤ pairResponse M.graph r u a y / 2 :=
    div_nonneg (pairResponse_nonneg _ hr ..) zero_le_two
  calc M.mark φ y * (σ a * ENNReal.ofReal (pairResponse M.graph r u a y / 2)) =
      σ a * ENNReal.ofReal (φ (M.place y)/(M.volume*M.time) * (pairResponse M.graph r u a y / 2)) := by
        rw [mark,mul_left_comm,ENNReal.ofReal_mul (by positivity)]
    _ ≤ σ a * ENNReal.ofReal (1/M.one κ r y * (M.reach M.q a y *
          (φ (M.place y)/(M.volume^3*M.unit) * M.ahead κ r u y) + M.ahead κ M.q a y *
            (φ (M.place y)/(M.volume^2*M.unit) * response M.graph r u y))) := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        have hk := mul_le_mul_of_nonneg_left h₃ (by positivity :
          0 ≤ φ (M.place y)/(M.volume*M.time)*(1/(M.volume*M.unit*M.one κ r y)))
        refine le_of_eq_of_le ?_ (hk.trans_eq ?_)
        · field_simp
        · field_simp
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hR',ENNReal.ofReal_mul hA',
          ENNReal.ofReal_mul (p := φ (M.place y)/(M.volume^2*M.unit)) (by positivity),spot]
        ring

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
