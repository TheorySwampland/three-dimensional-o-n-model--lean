module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Lift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric summation of the entire translated history. The sign and the initial delay remain independent, so the same estimate applies to the near and the far row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

open Boundary (fee)
open Shell (jump)

variable {P : Type} [MeasurableSpace P] {k d : ℕ} {c : ℕ → ℝ}

local notation "Y₁" => Both (X →L[ℝ] E)

def charged (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (γ : ℝ)
    (out : Bool) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) :
    Table.Map (P × ℕ) →L[ℝ] Both (X →L[ℝ] E) →L[ℝ] Both (X →L[ℝ] E) :=
  ∑' j, (roll X γ (jump k out d j)).comp (fee L c j)

variable [CompleteSpace E]

theorem charged_sum (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (T : Table.Map (P × ℕ)) (u : Y₁) :
    HasSum (fun j => roll X γ (jump k out d j) (fee L c j T) u)
      (charged X γ out k d L c T u) := by
  have h := hγ.1
  have hs := summable_geometric_of_lt_one
    (div_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (pow_pos h k).le)
    ((div_lt_one (pow_pos h _)).mpr hk)
  refine Boundary.gather_sum (fun j => (roll X γ (jump k out d j)).comp (fee L c j))
    (hs.mul_left (((γ^k)^d)⁻¹ * ‖L‖)) (fun _ => by positivity) (fun j a u => ?_) T u
  have he := ((fee L c j).le_opNorm a).trans (mul_le_mul_of_nonneg_right
    ((Boundary.fee_bound L c j).trans (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg L)))
    (norm_nonneg a))
  refine (roll_price hγ (jump k out d j) (fee L c j a) u).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (inv_nonneg.mpr (weight_pos hγ.1 _).le)) (norm_nonneg _)).trans_eq ?_)
  rw [weight,Shell.jump_size,pow_mul,pow_add,mul_inv,div_eq_mul_inv (1/2:ℝ) (γ^k),mul_pow,inv_pow]
  ring

theorem charged_sync (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (T : Table.Map (P × ℕ)) (u : Y₁) :
    charged X γ out k d L c T (sync u) = charged X γ out k d L c T u := by
  apply (charged_sum hγ hk out d L hc T (sync u)).unique
  exact (charged_sum hγ hk out d L hc T u).congr_fun fun _ => roll_sync hγ ..

theorem charged_at (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (T : Table.Map (P × ℕ)) (u : Y₁) (n : ℤ) (x : X) :
    HasSum (fun j => (c j • L (Boundary.level P j T)) (unweight γ (n+jump k out d j) u x))
      (unweight γ n (charged X γ out k d L c T u) x) := by
  let r := (weight γ n)⁻¹ • (ContinuousLinearMap.apply ℝ E x).comp
    (branch (E := X →L[ℝ] E) n)
  exact (r.hasSum (charged_sum hγ hk out d L hc T u)).congr_fun fun j =>
    (roll_at hγ _ (fee L c j T) u n x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
