module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Error.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Pairing

/-! At fixed support the positive private floor converts scalar errors into errors relative to the base test. The number in this estimate is fixed before taking the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite

open Finset MeasureTheory
open UniqueCFT.Report (Law splice)
open Recovery.Letter (Word)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m s N : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law B}
    {q : Law (I → B)} {κ χ : ℝ}

theorem floor_value (h : Base μ Q q κ) (hχ : χ ≤ 1)
    {f : (I → B) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1) (hI : Fintype.card I ≤ N) (x : I → B) :
    f x ≤ (κ⁻¹)^N * (q.mean f)^χ := by
  have he (y : I → B) : splice univ x y = x := by
    funext i
    exact ite_eq_left (mem_univ i)
  have h₀ := h.restore hf univ x (fun _ => (1:ℝ)) (C := 1) zero_le_one
    (fun _ => by simp)
  simp only [he,Law.mean_const,smul_eq_mul,mul_one,integral_const,probReal_univ,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (hf x).1,card_univ] at h₀
  have hv := q.mean_nonneg fun x => (hf x).1
  have hx : 1 ≤ κ⁻¹ := (one_le_inv₀ h.positive).mpr h.unit
  refine h₀.trans (mul_le_mul (pow_le_pow_right₀ hx hI) ?_ hv (pow_nonneg (zero_le_one.trans hx) _))
  rcases hv.eq_or_lt with hz|hp
  · exact hz.symm.le.trans (Real.rpow_nonneg hv _)
  have hm := Real.rpow_le_rpow_of_exponent_ge hp (q.mean_le fun y => (hf y).2) hχ
  rwa [Real.rpow_one] at hm

variable [Nonempty B] (K : Rules B m)

theorem central_bounded (ha : ∀ i ∈ A, ∃ z, i = Sum.inr z)
    {f : (↥A → B) → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {c : ℝ} (hc : ∀ x, f x ≤ c) (x : Word B s) :
    |central K ha f x| ≤ c := by
  rw [abs_of_nonneg (central_bound K ha hf x).1]
  let y := fun i : ↥L.leaf =>
    if h : i.val ∈ box s then x ⟨i.val,h⟩ else Classical.ofNonempty
  change relay K (f ∘ stops A ha) y ≤ c
  calc
    _ ≤ c * relay K (fun _ => (1:ℝ)) y := by
      rw [relay,relay,mul_sum]
      refine sum_le_sum fun z _ => ?_
      split
      · rw [mul_one,mul_comm c]
        refine mul_le_mul_of_nonneg_left (hc _) (prod_nonneg ?_)
        rintro ⟨⟨_|j,v⟩,hv⟩ _
        · exact zero_le_one
        exact (Law.positive ..).le
      rw [mul_zero]
    _ = c := by rw [relay_one (K 0 0 Classical.ofNonempty),mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite
end
