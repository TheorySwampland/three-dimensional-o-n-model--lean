module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Final

/-! Events of the prefix against functions of the final radii. The marks after the
radii r are part of the marks of the whole path, and a weight at most one in the
radii of the prefix is split from a function of the final radii by the product
inequality, so only its mass with the leg and a second moment of the whole path
remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {σ τ : I → ℝ≥0∞} {l : List (I → ℝ≥0∞)}

/-- The marks after the radii r are part of the marks of the whole path from q. -/
theorem beat_lag (hr : 0 ≤ r) (hrq : r ≤ q) (φ : I → ℝ≥0∞) (τ : I → ℝ≥0∞) (u : I) :
    (∑ y, φ y * beat g τ u y r) * Z g r ≤ stop g τ (fun s => lag φ q s * Z g s) u r := by
  have h₁ := hop_stop g hr φ τ u
  have h₂ := hop_lag g φ τ (Φ := fun _ => Z g) (fun _ => measurable_Z g) u r
  calc (∑ y, φ y * beat g τ u y r) * Z g r = hop g φ (stop g τ (Z g)) u r := h₁.symm
    _ = hop g τ (fun _ s => lag φ r s * Z g s) u r := h₂.symm
    _ ≤ hop g τ (fun _ s => lag φ q s * Z g s) u r := by
      refine hop_mono g le_rfl hr (fun y s _ hs => mul_le_mul' ?_ le_rfl) u
      exact Finset.sum_le_sum fun x _ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (hrq x) _))

/-- The product inequality for a weight at most one. -/
theorem weight_product {w x c : ℝ≥0∞} (hw : w ≤ 1) (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    w * x ≤ c * w + c⁻¹ * (x * x) := by
  rcases le_or_gt x c with h | h
  · exact le_add_right ((mul_le_mul' (le_refl w) h).trans_eq (mul_comm _ _))
  · refine le_add_left ?_
    calc w * x ≤ 1 * x := mul_le_mul' hw le_rfl
      _ = c⁻¹ * (c * x) := by rw [one_mul,← mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul]
      _ ≤ c⁻¹ * (x * x) := mul_le_mul' le_rfl (mul_le_mul' h.le le_rfl)

/-- A function of the final radii after r, as a stage of the prefix, has the total of the final radii. -/
theorem mass_stop {X : Reading I} :
    mass g σ l (fun u r => stop g τ (fun s => X s * Z g s) u r / Z g r) q = final g σ l τ X q := by
  have h : (fun u r => stop g τ (fun s => X s * Z g s) u r / Z g r * Z g r) =
      stop g τ (fun s => X s * Z g s) :=
    funext fun u => funext fun r => ENNReal.div_mul_cancel (Z_pos g r).ne' (Z_top g r)
  unfold _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.mass _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.final
  rw [h]

/-- A weight at most one in the radii of the prefix, against a function of the final radii. -/
theorem event_split (hq : 0 ≤ q) {W : Reading I} (hW : Measurable W) (hW₁ : ∀ r, W r ≤ 1)
    {X : Reading I} (hX : Measurable X) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    mass g σ l (fun u r => W r * (stop g τ (fun s => X s * Z g s) u r / Z g r)) q ≤
      c * mass g σ l (fun u r => W r * leg g τ u r) q + c⁻¹ * final g σ l τ (fun s => X s * X s) q := by
  have hZ := measurable_Z g
  have hXX : Measurable fun s => X s * X s * Z g s := (hX.mul hX).mul hZ
  have hpt (u : I) (r : I → ℝ) (hr : 0 ≤ r) : W r * (stop g τ (fun s => X s * Z g s) u r / Z g r) * Z g r ≤
      c * (W r * leg g τ u r) * Z g r + c⁻¹ * stop g τ (fun s => X s * X s * Z g s) u r := by
    rw [mul_assoc,ENNReal.div_mul_cancel (Z_pos g r).ne' (Z_top g r)]
    have h₁ : W r * stop g τ (fun s => X s * Z g s) u r = stop g τ (fun s => W r * (X s * Z g s)) u r := by
      exact (congrFun (hop_scale g τ (Φ := fun _ s => X s * Z g s) (fun _ => hX.mul hZ) (W r) u) r).symm
    have h₂ : stop g τ (fun s => W r * (X s * Z g s)) u r ≤
        stop g τ (fun s => c * W r * Z g s + c⁻¹ * (X s * X s * Z g s)) u r :=
      hop_mono g le_rfl hr (fun _ s _ _ => by
        rw [← mul_assoc,← mul_assoc,← add_mul]
        exact mul_le_mul' (weight_product (hW₁ r) hc hc') le_rfl) u
    have h₃ : stop g τ (fun s => c * W r * Z g s + c⁻¹ * (X s * X s * Z g s)) u r =
        c * W r * stop g τ (Z g) u r + c⁻¹ * stop g τ (fun s => X s * X s * Z g s) u r := by
      rw [stop,hop_add g τ (fun _ => hZ.const_mul _),hop_scale g τ (fun _ => hZ) (c * W r) u,
        hop_scale g τ (fun _ => hXX) c⁻¹ u]
      rfl
    rw [h₁]
    refine h₂.trans_eq ?_
    rw [h₃,stop_leg g hr]
    ring
  unfold _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.mass
  refine (ENNReal.div_le_div_right (start_mono fun a => walk_mono g l hq
    (fun u r hr _ => hpt u r hr) a) _).trans ?_
  have hm₁ (u : I) : Measurable fun r => c * (W r * leg g τ u r) * Z g r :=
    ((hW.mul (measurable_leg g τ u)).const_mul c).mul hZ
  have hm₂ (u : I) : Measurable (stop g τ (fun s => X s * X s * Z g s) u) := measurable_stop g τ hXX u
  simp only [walk_add g l hm₁,walk_scale g l hm₂,start,mul_add,Finset.sum_add_distrib,ENNReal.add_div]
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · exact mass_scale g (σ := σ) (l := l) (q := q) (fun u => hW.mul (measurable_leg g τ u)) c
  · unfold _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.final start
    simp only [mul_left_comm (σ _) c⁻¹]
    rw [← Finset.mul_sum,mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
