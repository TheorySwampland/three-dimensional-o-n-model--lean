module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Lower the spherical price by the exact per-derivative reserve. The polynomial graph cost uses the actual spherical extent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

def mass (x : W) := Surface.size F (1/(m:ℝ)) x.2.val

theorem mass_nonneg (x : W) : 0 ≤ mass x := Surface.size_nonneg ..

def loss (h : η.val < θ.val) (n k : ℕ) (x : W) :=
  Surface.relax (Start.width h n (k+1)) (Start.width h n k) x

theorem loss_measurable (h : η.val < θ.val) (n k : ℕ) :
    Measurable (loss (M := M) (I := I) (Z := Z) (m := m) h n k) :=
  Surface.relax_measurable _ _

theorem loss_pos (h : η.val < θ.val) (n k : ℕ) (x : W) : 0 < loss h n k x :=
  Real.exp_pos _

theorem loss_le (h : η.val < θ.val) (n k : ℕ) (x : W) : |loss h n k x| ≤ 1 :=
  Surface.relax_le ..

theorem loss_eq (h : η.val < θ.val) (hk : k < n) (x : W) :
    loss h n k x = exp (-((θ.val-η.val)/n)*mass x) := by
  rw [loss,Surface.relax,Start.width_step h hk,sub_sub_cancel,
    max_eq_right (div_nonneg (sub_nonneg.mpr h.le) (Nat.cast_nonneg _))]
  rfl

theorem loss_price (h : η.val < θ.val) (hk : k < n) (x : W) :
    Surface.charge (Start.width h n k) x * loss h n k x =
      Surface.charge (Start.width h n (k+1)) x := by
  rw [loss_eq h hk,Surface.charge,Surface.charge,Surface.price,Surface.price,
    Start.width_step h hk,mass,mul_assoc _ (exp _),← Real.exp_add,neg_mul,← sub_eq_add_neg,← sub_mul]

theorem loss_size (h : η.val < θ.val) (hk : k < n) (x : W) :
    loss h n k x * mass x ≤ n * (θ.val-η.val)⁻¹ := by
  let d := θ.val-η.val
  have hd : 0 < d := sub_pos.mpr h
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hp := div_pos hd hn
  rw [loss_eq h hk,neg_mul,Real.exp_neg]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ((d/n)*mass x) / exp (d/n*mass x) := by unfold d; ring
    _ ≤ 1 := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      rw [one_mul]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    _ = _ := by change 1 = d/n * (n*d⁻¹); field_simp

theorem loss_bound (hB : 1 ≤ B) (h : η.val < θ.val) (hk : k < n) (hh : h₀ ≤ n)
    (x : W) (i : ℕ) :
    loss h n k x * ((h₀ + mass x) * B^(i+1)) ≤ n * Start.factor B (θ.val-η.val)^(i+1) := by
  have hd := sub_pos.mpr h
  have hp : 0 < B := one_pos.trans_le hB
  have he : loss h n k x * (h₀ + mass x) ≤ n * (1+(θ.val-η.val)⁻¹) := by
    rw [mul_add,mul_add,mul_one]
    exact add_le_add ((mul_le_of_le_one_left (Nat.cast_nonneg h₀)
      ((le_abs_self _).trans (loss_le h n k x))).trans (Nat.cast_le.mpr hh)) (loss_size h hk x)
  rw [← mul_assoc,Start.factor,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (Nat.cast_nonneg _))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
