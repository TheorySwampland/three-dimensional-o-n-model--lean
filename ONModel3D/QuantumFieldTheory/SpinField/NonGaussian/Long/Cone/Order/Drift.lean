module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Point
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Field

/-! The distance of the local readings from their product limits, summed over a ball. Along a path it grows at most by the loss of the local readings, and the sites with a large distance have a small relative volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

namespace Medium
variable (M : Medium) {G f h κ : Space → ℝ} {α ρ η : ℝ} {r s : M.I → ℝ} {y : M.I}

/-- The sites in the ball of radius ρ. -/
def within (ρ : ℝ) : Finset M.I := Finset.univ.filter fun y => ‖M.place y‖ ≤ ρ

theorem mem_within : y ∈ M.within ρ ↔ ‖M.place y‖ ≤ ρ := by simp [within]

/-- The distance of one local leg and one local mark from their limits. -/
def slip (G : Space → ℝ) (α : ℝ) (f h : Space → ℝ) (r : M.I → ℝ) (y : M.I) : ℝ :=
  |M.one f r y - pot G f (M.place y)| +
    |M.two f h r y - α * pot G f (M.place y) * pot G h (M.place y)|

def drift (G : Space → ℝ) (α ρ : ℝ) (f h : Space → ℝ) (r : M.I → ℝ) : ℝ≥0∞ :=
  ∑ y ∈ M.within ρ, ENNReal.ofReal (M.slip G α f h r y / M.volume)

/-- The loss of one local leg and one local mark at y between the initial radii and r. -/
def drop (f h : Space → ℝ) (r : M.I → ℝ) (y : M.I) : ℝ :=
  (M.one f M.q y - M.one f r y) + (M.two f h M.q y - M.two f h r y)

/-- One mark at y before the weight τ, weighted with the loss at y. -/
def fade (φ f h : Space → ℝ) (τ : M.I → ℝ≥0∞) : M.I → Chain.Reading M.I :=
  fun u r => ∑ y, ENNReal.ofReal (M.drop f h r y) * (M.mark φ y * beat M.graph τ u y r)

/-- The loss of the local readings in the ball, relative to its volume. -/
def lost (ρ : ℝ) (f h : Space → ℝ) (r : M.I → ℝ) : ℝ≥0∞ :=
  ∑ y ∈ M.within ρ, ENNReal.ofReal
    (((M.one f M.q y - M.one f r y) + (M.two f h M.q y - M.two f h r y)) / M.volume)

theorem two_nonneg (hr : 0 ≤ r) (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (y : M.I) :
    0 ≤ M.two f h r y :=
  div_nonneg (cross_nonneg _ hr (fun _ => hf _) (fun _ => hh _) _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) M.unit_pos.le) M.time_pos.le)

theorem one_mono (hf : ∀ x, 0 ≤ f x) (h : r ≤ s) (y : M.I) : M.one f r y ≤ M.one f s y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (response_mono _ h ..) (hf _))
    (mul_nonneg M.volume_pos.le M.unit_pos.le)

theorem two_mono (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) (hs : r ≤ s) (y : M.I) :
    M.two f h r y ≤ M.two f h s y := by
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two)
    (mul_nonneg (mul_nonneg (sq_nonneg _) M.unit_pos.le) M.time_pos.le)
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (pairResponse_mono _ hr hs ..) (mul_nonneg (hf _) (hh _))

theorem drop_self (f h : Space → ℝ) (y : M.I) : M.drop f h M.q y = 0 := by
  rw [drop,sub_self,sub_self,add_zero]

/-- Along a path the distance from the limits grows at most by the loss. -/
theorem slip_drop (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) (hq : r ≤ M.q) (y : M.I) :
    M.slip G α f h r y ≤ M.slip G α f h M.q y + M.drop f h r y := by
  have h₁ := M.one_mono hf hq y
  have h₂ := M.two_mono hf hh hr hq y
  have k₁ := abs_sub_le (M.one f r y) (M.one f M.q y) (pot G f (M.place y))
  have k₂ := abs_sub_le (M.two f h r y) (M.two f h M.q y)
    (α * pot G f (M.place y) * pot G h (M.place y))
  rw [abs_sub_comm (M.one f r y) (M.one f M.q y),abs_of_nonneg (sub_nonneg.mpr h₁)] at k₁
  rw [abs_sub_comm (M.two f h r y) (M.two f h M.q y),abs_of_nonneg (sub_nonneg.mpr h₂)] at k₂
  unfold slip drop
  linarith only [k₁,k₂]

theorem continuous_one (f : Space → ℝ) (y : M.I) : Continuous fun r => M.one f r y :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_response ..)).div_const _

theorem continuous_two (f h : Space → ℝ) (y : M.I) : Continuous fun r => M.two f h r y :=
  ((continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_pairResponse ..)).div_const _).div_const _

theorem measurable_fade (φ f h : Space → ℝ) (τ : M.I → ℝ≥0∞) (u : M.I) :
    Measurable (M.fade φ f h τ u) := Finset.measurable_sum _ fun y _ =>
  (((continuous_const.sub (M.continuous_one f y)).add (continuous_const.sub
    (M.continuous_two f h y))).measurable.ennreal_ofReal).mul
      ((measurable_beat M.graph τ u y).const_mul _)

theorem measurable_lost (f h : Space → ℝ) : Measurable (M.lost ρ f h) :=
  Finset.measurable_sum _ fun y _ => Continuous.measurable (((continuous_const.sub
    (M.continuous_one f y)).add (continuous_const.sub (M.continuous_two f h y))).div_const _)
      |>.ennreal_ofReal

/-- The sites of the ball where some local reading is off by more than η. -/
def far (G : Space → ℝ) (α ρ η : ℝ) (κ f : Space → ℝ) (r : M.I → ℝ) : Set M.I :=
  {y | ‖M.place y‖ ≤ ρ ∧
    (η < M.slip G α κ κ r y ∨ η < M.slip G α κ f r y ∨ η < M.slip G α f f r y)}

theorem continuous_slip (f h : Space → ℝ) (y : M.I) : Continuous fun r => M.slip G α f h r y :=
  ((M.continuous_one f y).sub continuous_const).abs.add
    ((M.continuous_two f h y).sub continuous_const).abs

theorem seen_far (κ f : Space → ℝ) : Seen (M.far G α ρ η κ f) := fun y => by
  have hs (a b : Space → ℝ) : MeasurableSet {r | η < M.slip G α a b r y} :=
    measurableSet_lt measurable_const (M.continuous_slip a b y).measurable
  exact (MeasurableSet.const _).inter ((hs κ κ).union ((hs κ f).union (hs f f)))

theorem slip_nonneg (f h : Space → ℝ) (r : M.I → ℝ) (y : M.I) : 0 ≤ M.slip G α f h r y := by
  unfold slip
  positivity

theorem size_far (hη : 0 < η) (κ f : Space → ℝ) (r : M.I → ℝ) :
    M.size (M.far G α ρ η κ f r) ≤ ENNReal.ofReal (1/η) *
      (M.drift G α ρ κ κ r + M.drift G α ρ κ f r + M.drift G α ρ f f r) := by
  classical
  have hV := M.volume_pos
  have hs : M.size (M.far G α ρ η κ f r) =
      ∑ y ∈ M.within ρ, (M.far G α ρ η κ f r).indicator (fun _ => ENNReal.ofReal (1/M.volume)) y := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    exact Set.indicator_of_notMem (fun h : y ∈ M.far G α ρ η κ f r => hy (M.mem_within.mpr h.1)) _
  rw [hs,drift,drift,drift,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h₁ := M.slip_nonneg (G := G) (α := α) κ κ r y
  have h₂ := M.slip_nonneg (G := G) (α := α) κ f r y
  have h₃ := M.slip_nonneg (G := G) (α := α) f f r y
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  by_cases hy : y ∈ M.far G α ρ η κ f r
  · rw [Set.indicator_of_mem hy]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div,← add_div,div_mul_div_comm,one_mul,div_le_div_iff₀ hV (mul_pos hη hV)]
    have h : η ≤ M.slip G α κ κ r y + M.slip G α κ f r y + M.slip G α f f r y := by
      obtain h | h | h := hy.2 <;> linarith only [h,h₁,h₂,h₃]
    nlinarith only [mul_le_mul_of_nonneg_right h hV.le]
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-- A far site after a prefix is a far site of the initial radii or has a large loss. -/
theorem far_drop (hκ : ∀ x, 0 ≤ κ x) (hf : ∀ x, 0 ≤ f x) (hr : 0 ≤ r) (hq : r ≤ M.q)
    (hy : y ∈ M.far G α ρ η κ f r) (h : y ∉ M.far G α ρ (η/2) κ f M.q) :
    η/2 < M.drop κ κ r y ∨ η/2 < M.drop κ f r y ∨ η/2 < M.drop f f r y := by
  have hn : ¬(η/2 < M.slip G α κ κ M.q y ∨ η/2 < M.slip G α κ f M.q y ∨
    η/2 < M.slip G α f f M.q y) := fun hs => h ⟨hy.1,hs⟩
  simp only [not_or,not_lt] at hn
  have h₁ := M.slip_drop (G := G) (α := α) hκ hκ hr hq y
  have h₂ := M.slip_drop (G := G) (α := α) hκ hf hr hq y
  have h₃ := M.slip_drop (G := G) (α := α) hf hf hr hq y
  rcases hy.2 with hs | hs | hs
  · exact .inl (by linarith only [hs,h₁,hn.1])
  · exact .inr (.inl (by linarith only [hs,h₂,hn.2.1]))
  · exact .inr (.inr (by linarith only [hs,h₃,hn.2.2]))

theorem drop_nonneg (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hr : 0 ≤ r) (hq : r ≤ M.q) (y : M.I) :
    0 ≤ M.drop f h r y := add_nonneg (sub_nonneg.mpr (M.one_mono hf hq y))
      (sub_nonneg.mpr (M.two_mono hf hh hr hq y))

/-- Away from the far sites all five local readings are close to their limits. -/
theorem close_near (hy : ‖M.place y‖ ≤ ρ) (h : y ∉ M.far G α ρ η κ f r) :
    Close η α (pot G κ (M.place y)) (pot G f (M.place y)) (M.one κ r y) (M.one f r y)
      (M.two κ κ r y) (M.two κ f r y) (M.two f f r y) := by
  have hn : ¬(η < M.slip G α κ κ r y ∨ η < M.slip G α κ f r y ∨ η < M.slip G α f f r y) :=
    fun hs => h ⟨hy,hs⟩
  simp only [not_or,not_lt,slip] at hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h₁,
    (le_add_of_nonneg_right (abs_nonneg _)).trans h₃,(le_add_of_nonneg_left (abs_nonneg _)).trans h₁,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h₂,(le_add_of_nonneg_left (abs_nonneg _)).trans h₃⟩

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
