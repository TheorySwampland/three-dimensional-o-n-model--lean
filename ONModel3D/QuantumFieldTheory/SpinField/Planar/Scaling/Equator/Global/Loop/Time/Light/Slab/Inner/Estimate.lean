module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Removing the pressure allowance from an inner cylinder estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Filter StatisticalMechanics

/-- T is the ordinary time period. The two tilted widths D and E
have integral repetition counts, and each leaves a positive gap. -/
structure Geometry (T d : ℕ+) (h D E q₁ q₂ R : ℕ) : Prop where
  x_pos : 0 < q₁
  y_pos : 0 < q₂
  x_period : T.val = 4*q₁*d.val
  y_period : T.val = 4*q₂*(h+1)
  x_width : (q₁+1)*D = q₁*d.val
  y_width : (q₂+1)*E = q₂*(h+1)
  x_even : Even D
  y_even : Even E
  x_margin : D + 32*R ≤ d.val
  y_margin : E + 32*R ≤ h+1
  x_room : 32*R ≤ D
  y_room : 32*R ≤ E

/-- A single statement for the replicated cylinder, uniform over
all angular matrices, orientations and time filters. -/
def Bound (n H m : ℕ) (T d : ℕ+) (h D E R : ℕ) : Prop :=
  ∀ (F : Family n) (τ : ℤ), F.Fits T d h D E R τ →
    (∀ i, Cancellation m H (F.weight i)) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I (Flat.Layer n T (2*d)) ℂ),
        Gᴴ * G = Flat.layer n T (2*d) →
        ‖F.operator T d h G‖ ≤
          Real.exp ((h+1:ℝ) * (T.val * (2 * (d.val:ℝ) * Flat.pressure)) - 600*m)

def Estimate : Prop :=
  ∀ H : ℕ, 0 < H → ∃ J : ℕ, 0 < J ∧
    ∀ (T d : ℕ+) (h D E q₁ q₂ R m n : ℕ), 0 < m → J*m ≤ R →
      Geometry T d h D E q₁ q₂ R →
      ∀ a : ℝ, Band.Price n (2*m) (2*T.val) a →
        (T.val:ℝ) * (2*d.val) * (2*(h+1)) * (a - Flat.pressure) ≤ m →
        Bound n H m T d h D E R

namespace Geometry

variable {T d : ℕ+} {h D E q₁ q₂ R : ℕ} (g : Geometry T d h D E q₁ q₂ R)

include g in
theorem width_le : 2*d.val ≤ T.val := by
  rw [g.x_period]
  exact Nat.mul_le_mul_right _ (by have := g.x_pos; omega)

include g in
theorem height_le : 2*(h+1) ≤ T.val := by
  rw [g.y_period]
  exact Nat.mul_le_mul_right _ (by have := g.y_pos; omega)

include g in
private theorem cost (m : ℕ) :
    (T.val:ℝ) * (2*d.val) * (2*(h+1)) *
      (Flat.pressure + ((2*m:ℕ):ℝ) / (2 * (((2*T.val:ℕ):ℝ))^3) - Flat.pressure) ≤ m := by
  rw [add_sub_cancel_left]
  have h₁ : (2:ℝ)*d.val ≤ T.val := by exact_mod_cast g.width_le
  have h₂ : (2:ℝ)*(h+1) ≤ T.val := by exact_mod_cast g.height_le
  have ht : 0 < (T.val:ℝ) := by exact_mod_cast T.pos
  push_cast
  calc
    _ ≤ (2*T.val:ℝ) * (2*T.val:ℝ) * (2*T.val:ℝ) * (2*m / (2*(2*T.val:ℝ)^3)) := by
      have h₀ : (T.val:ℝ) ≤ 2*T.val := by linarith
      gcongr ?_ * ?_ * ?_ * _ <;> linarith only [h₁,h₂,h₀]
    _ = m := by field_simp

end Geometry

/-- Fix the frequency order and periods first. The angular resolution
can then be chosen before the insertions, virtual legs and filters. -/
theorem Estimate.eventual (he : Estimate) (H : ℕ) (hH : 0 < H) :
    ∃ J : ℕ, 0 < J ∧ ∀ C : ℕ, 0 < C → ∀ᶠ m : ℕ in atTop,
      ∀ (T d : ℕ+) (h D E q₁ q₂ R : ℕ), J*m ≤ R → T.val ≤ C*m →
        Geometry T d h D E q₁ q₂ R → ∀ᶠ n in atTop, Bound n H m T d h D E R := by
  obtain ⟨J,hJ,h⟩ := he H hH
  refine ⟨J,hJ,fun C hC => ?_⟩
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Cylinder.Shape.eventually_width.mp (Band.price C hC))
  filter_upwards [eventually_ge_atTop u.val,eventually_gt_atTop 0]
    with m hm hm₀ T d k D E q₁ q₂ R hr ht g
  let r : ℕ+ := ⟨2*m,by omega⟩
  have hmR : m ≤ R := (Nat.le_mul_of_pos_left _ hJ).trans hr
  have hlow : r.val ≤ 2*T.val := by
    have := g.x_margin
    have := g.width_le
    change 2*m ≤ _
    omega
  have hhigh : 2*T.val ≤ C*r.val := by
    change _ ≤ C*(2*m)
    rw [mul_left_comm C 2 m]
    exact Nat.mul_le_mul_left _ ht
  have hru : u ≤ r := by change u.val ≤ 2*m; omega
  filter_upwards [hu r hru ⟨m,two_mul m⟩ _ hlow hhigh] with n hn
  exact h T d k D E q₁ q₂ R m n hm₀ hr g _ hn (g.cost m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
