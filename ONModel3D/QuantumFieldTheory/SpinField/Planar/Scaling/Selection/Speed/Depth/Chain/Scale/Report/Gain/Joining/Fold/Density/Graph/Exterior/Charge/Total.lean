module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

/-! Sum the entire exterior at the level of continuous linear functionals. One bound controls the omitted tail in every coefficient and at either sign of time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}
open Flow.Room (Ample)
variable (a : Ample F N F.bound) (hf : Flow.Fit F) (h : Time.Margin F δ)
    (α : Wide) (c : Option (Fin F.ends.count))

def total : Table.Map Hulled →L[ℝ] ℝ :=
  ∑' j, integral a hf h α c j

theorem summable :
    Summable (fun j => integral a hf h α c j) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ))
      (by norm_num)).mul_left (F.bound * price F N δ))
    (integral_bound a hf h α c)

theorem sum_total (T : Table.Map Hulled) :
    HasSum (fun j => integral a hf h α c j T) (total a hf h α c T) :=
  (ContinuousLinearMap.apply ℝ ℝ T).hasSum (summable a hf h α c).hasSum

theorem total_count (T : Table.Map Hulled) :
    (∫ j : ℕ, integral a hf h α c j T ∂Measure.count) = total a hf h α c T :=
  Flow.count_series (sum_total a hf h α c T)

theorem remainder (T : Table.Map Hulled) (J : ℕ) :
    |total a hf h α c T - ∑ j ∈ Finset.range J, integral a hf h α c j T| ≤
      (F.bound * price F N δ * ‖T‖) * (1-3/4)⁻¹ * (3/4)^J := by
  rw [← Real.norm_eq_abs]
  refine tail_price (by constructor <;> norm_num : (3/4:ℝ) ∈ Set.Ioo 0 1)
    (sum_total a hf h α c T) (fun j => ?_) J
  rw [mul_right_comm]
  exact ((integral a hf h α c j).le_opNorm T).trans
    (mul_le_mul_of_nonneg_right (integral_bound a hf h α c j) (norm_nonneg _))

def bundle : Table.Map Hulled →L[ℝ] Option (Fin F.ends.count) → ℝ :=
  ContinuousLinearMap.pi (total a hf h α)

theorem bundle_apply (T : Table.Map Hulled) :
    bundle a hf h α T c = total a hf h α c T := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
