module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Pointwise comparisons for the path from a single site. The plain form exchanges two terminal windows, and the same-sign triangle dominates an arbitrary weak end by a local window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open Bridge Bridge.Chain
open Height.Wave (Space)
open scoped ENNReal

theorem near_single {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    (r : I → ℝ) (y u : I) : near g r y (Pi.single u 1) = response g r u y := by
  rw [near,Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun z _ hz => by
    rw [Pi.single_eq_of_ne hz,zero_mul],Pi.single_eq_same,one_mul]

namespace Medium
variable (M : Medium) {f h κ : Space → ℝ} {r s : M.I → ℝ} {u y : M.I}

theorem one_nonneg (hf : ∀ x, 0 ≤ f x) (r : M.I → ℝ) (y : M.I) : 0 ≤ M.one f r y :=
  div_nonneg (near_nonneg _ (fun _ => hf _) _) (mul_nonneg M.volume_pos.le M.unit_pos.le)

theorem ahead_nonneg (hr : 0 ≤ r) (hf : ∀ x, 0 ≤ f x) (u y : M.I) : 0 ≤ M.ahead f r u y :=
  div_nonneg (cross_nonneg _ hr (Pi.single_nonneg.mpr zero_le_one) (fun _ => hf _) _)
    M.time_pos.le

theorem reach_nonneg (r : M.I → ℝ) (u y : M.I) : 0 ≤ M.reach r u y :=
  mul_nonneg M.volume_pos.le (response_nonneg ..)

/-- The exchange of the window f for κ in relative units. -/
theorem exchange (hr : 0 ≤ r) (hκ : ∀ x, 0 ≤ κ x) (hp : 0 < M.one κ r y) (f : Space → ℝ)
    (u : M.I) :
    (M.one κ r y^2 * M.ahead f r u y - M.one κ r y * M.one f r y * M.ahead κ r u y -
      M.reach r u y * (M.one κ r y * M.two κ f r y - M.one f r y * M.two κ κ r y))^2 ≤
      2 * M.one κ r y * M.reach r u y * M.ahead κ r u y *
        (2 * M.one κ r y * M.one f r y * M.two κ f r y - M.one κ r y^2 * M.two f f r y -
          M.one f r y^2 * M.two κ κ r y) := by
  have hV := M.volume_pos
  have hU := M.unit_pos
  have hT := M.time_pos
  have e₁ (f : Space → ℝ) : near M.graph r y (f ∘ M.place) = M.volume * M.unit * M.one f r y := by
    rw [one]; field_simp
  have e₂ (f h : Space → ℝ) : cross M.graph r y (f ∘ M.place) (h ∘ M.place) =
      M.volume^2 * M.unit * M.time * M.two f h r y := by rw [two]; field_simp
  have e₃ (f : Space → ℝ) : cross M.graph r y (Pi.single u 1) (f ∘ M.place) =
      M.time * M.ahead f r u y := by rw [ahead]; field_simp
  have e₄ : near M.graph r y (Pi.single u 1) = M.reach r u y / M.volume := by
    rw [near_single,reach]; field_simp
  have hn : 0 < near M.graph r y (κ ∘ M.place) := by rw [e₁]; positivity
  have h := Order.exchange M.graph hr (u := Pi.single u 1) (κ := κ ∘ M.place)
    (Pi.single_nonneg.mpr zero_le_one) (fun _ => hκ _) hn (f ∘ M.place)
  rw [defect,cross_comm _ _ _ (κ ∘ M.place) (Pi.single u 1),e₁,e₁,e₂,e₂,e₂,e₃,e₃,e₄] at h
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (M.volume^2*M.unit^2*M.time)^2)
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · field_simp
  · field_simp

/-- The weak end a is dominated by the window κ and the leg to the marked site. -/
theorem dominate (hr : 0 ≤ r) (a u y : M.I) (hκ : ∀ x, 0 ≤ κ x) :
    pairResponse M.graph r u a y / 2 * (M.volume * M.unit * M.one κ r y) ≤
      M.time * M.ahead κ r u y * response M.graph r a y +
        cross M.graph r y (Pi.single a 1) (κ ∘ M.place) * response M.graph r u y := by
  have hV := M.volume_pos
  have hU := M.unit_pos
  have hT := M.time_pos
  rw [show M.volume * M.unit * M.one κ r y = near M.graph r y (κ ∘ M.place) by
    rw [one]; field_simp,show M.time * M.ahead κ r u y =
      cross M.graph r y (Pi.single u 1) (κ ∘ M.place) by rw [ahead]; field_simp,
    M.cross_single,M.cross_single,near,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := pairResponse_triangle M.graph hr u a c y
  have hc := mul_le_mul_of_nonneg_left h (hκ (M.place c))
  simp only [Function.comp_apply]
  linarith only [hc]

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
