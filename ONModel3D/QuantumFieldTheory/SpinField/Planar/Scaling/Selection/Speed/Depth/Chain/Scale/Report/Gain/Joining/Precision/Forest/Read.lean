module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor

/-! A price-normalized measurable reading acts continuously on the
normal measure space. On each point mass the price is restored
before the measurement, giving exactly the original reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network
open Letter.Period.Magnetic (N)
open Acceleration.Support (tensor tensor_bound tensor_dirac)

variable {Y : Type} [MeasurableSpace Y] {p : Y → ℝ}

structure Read (p : Y → ℝ) where
  value : Y → ℝ
  positive : ∀ y, 0 < p y
  measurable : Measurable fun y => value y / p y
  bound : ∀ y, |value y| ≤ p y

namespace Read

variable (r : Read p)

def table : Table.Map Y :=
  Table.ofBound _ r.measurable 1 fun y => by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (r.positive y)]
    exact div_le_one_of_le₀ (r.bound y) (r.positive y).le

def test : N Y →L[ℝ] ℝ := (N.eval Y).flip r.table

theorem contract : ‖r.test‖ ≤ 1 := by
  have ht : ‖r.table‖ ≤ 1 := (Table.norm_le zero_le_one).mpr (fun y => by
    rw [table,Table.ofBound_apply,Real.norm_eq_abs,abs_div,abs_of_pos (r.positive y)]
    exact div_le_one_of_le₀ (r.bound y) (r.positive y).le)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ => ?_
  rw [one_mul]
  exact (N.norm_pair μ r.table).trans (mul_le_of_le_one_right (norm_nonneg μ) ht)

theorem point (y : Y) : r.test (p y • N.dirac y) = r.value y := by
  rw [map_smul,smul_eq_mul]
  change p y * r.table y = _
  rw [table,Table.ofBound_apply,mul_div_cancel₀ _ (r.positive y).ne']

end Read

variable {n : ℕ} {α : Fin n → Type} [∀ i, MeasurableSpace (α i)] (a : ∀ i, α i)
    {w : ∀ i, α i → ℝ}

def joint (a : ∀ i, α i) (r : Read (fun y : ∀ i, α i => ∏ i, w i (y i))) :
    ContinuousMultilinearMap ℝ (fun i => N (α i)) ℝ :=
  r.test.compContinuousMultilinearMap (tensor a)

theorem joint_norm (r : Read (fun y : ∀ i, α i => ∏ i, w i (y i))) :
    ‖joint (w := w) a r‖ ≤ 1 :=
  (r.test.norm_compContinuousMultilinearMap_le (tensor a)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tensor_bound a)).trans r.contract)

theorem joint_point (r : Read (fun y : ∀ i, α i => ∏ i, w i (y i))) (y : ∀ i, α i) :
    joint (w := w) a r (fun i => w i (y i) • N.dirac (y i)) = r.value y := by
  change r.test (tensor a (fun i => w i (y i) • N.dirac (y i))) = _
  rw [(tensor a).map_smul_univ (fun i => w i (y i)) (fun i => N.dirac (y i)),tensor_dirac]
  exact r.point y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
