module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! The determinant comparison of `large-charge/conedrop.md` (4).
In the difference of the two sources, the label at `o` may be paired
to `y` or to `z`. The two terms give exactly one four-point reading
and one crossed product. No condition on the positions enters here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram XY

theorem fourier_determinant {I E : Type} [Fintype I] [Fintype E]
    (g : Graph I E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (o z x y : I) :
    fourier g.charge J (evaluation o / evaluation y) *
      fourier g.charge J (evaluation z / evaluation x) ≤
    fourier g.charge J (evaluation o * evaluation z / (evaluation x * evaluation y)) +
      fourier g.charge J (evaluation z / evaluation y) *
        fourier g.charge J (evaluation o / evaluation x) := by
  let p := evaluation o / evaluation y
  let r := evaluation z / evaluation x
  have h := fourier_switch g hJ p r o x y z (by
    rw [div_eq_mul_inv p,show r⁻¹ = evaluation x / evaluation z from inv_div _ _]
    exact div_mul_div_comm _ _ _ _)
  have hv : p * evaluation y / evaluation o = 1 := by
    rw [show p * evaluation y = evaluation o from div_mul_cancel _ _,div_self']
  have hf : r * evaluation o / evaluation y =
      evaluation o * evaluation z / (evaluation x * evaluation y) := by
    unfold r
    rw [div_mul_eq_mul_div,div_div,mul_comm (evaluation z)]
  have hz : p * evaluation z / evaluation o = evaluation z / evaluation y := by
    unfold p
    rw [div_mul_eq_mul_div,div_div,mul_comm (evaluation y),mul_div_mul_left_eq_div]
  have ho : r * evaluation o / evaluation z = evaluation o / evaluation x := by
    unfold r
    rw [div_mul_eq_mul_div,div_div,mul_comm (evaluation x),mul_div_mul_left_eq_div]
  rw [hv,hf,hz,ho,fourier_one,one_mul] at h
  exact h

variable {β : ℝ}

theorem freeLaw_fourPoint_determinant (hβ : 0 ≤ β) {Λ : Finset Site} (o z x y : ↥Λ) :
    freeResponse hβ Λ o.val y.val * freeResponse hβ Λ z.val x.val ≤
      fourPoint (freeLaw β Λ) o.val z.val x.val y.val +
      freeResponse hβ Λ z.val y.val * freeResponse hβ Λ o.val x.val := by
  have he (a b : ↥Λ) :
      fourier (freeGraph hβ Λ).charge (freeGraph hβ Λ).coupling (evaluation a / evaluation b) =
        freeResponse hβ Λ a.val b.val := by
    rw [freeResponse,dite_eq_left ⟨a.property,b.property⟩,response_one]
  simpa only [he,freeGraph_fourPoint] using
    fourier_determinant (freeGraph hβ Λ) (freeGraph hβ Λ).nonneg o z x y

private theorem determinant_le (hβ : 0 ≤ β) (o z x y : Site) :
    spinTwoPoint (freeState β) (y-o) * spinTwoPoint (freeState β) (x-z) ≤
      fourPoint (freeState β) o z x y +
      spinTwoPoint (freeState β) (y-z) * spinTwoPoint (freeState β) (x-o) := by
  have ht := tendsto_freeResponse hβ eventually_subset_box
  refine le_of_tendsto_of_tendsto ((ht o y).mul (ht z x))
    ((tendsto_fourPoint hβ eventually_subset_box o z x y).add ((ht z y).mul (ht o x))) ?_
  filter_upwards [eventually_subset_box {o,z,x,y}] with r hr
  exact freeLaw_fourPoint_determinant hβ (Λ := box r) ⟨o,hr (by simp)⟩ ⟨z,hr (by simp)⟩
    ⟨x,hr (by simp)⟩ ⟨y,hr (by simp)⟩

/-- Interchanging the two negative labels gives the other sign of the determinant. -/
theorem fourPoint_determinant (hβ : 0 ≤ β) (o z x y : Site) :
    |spinTwoPoint (freeState β) (y-o) * spinTwoPoint (freeState β) (x-z) -
      spinTwoPoint (freeState β) (x-o) * spinTwoPoint (freeState β) (y-z)| ≤
      fourPoint (freeState β) o z x y := by
  have h₁ := determinant_le hβ o z x y
  have h₂ := determinant_le hβ o z y x
  rw [fourPoint_comm_right] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
