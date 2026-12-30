module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Estimate

/-! Discard the thermal pressure allowance with a width threshold
uniform over the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner

open Filter StatisticalMechanics Matrix
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Inner (Family Geometry)
open scoped Matrix Matrix.Norms.L2Operator

def Bound (β : Length.Band) (n H m : ℕ) (T d : ℕ+) (h D E R : ℕ) : Prop :=
  ∀ (F : Family n) (τ : ℤ), F.Fits T d h D E R τ →
    (∀ i, Cancellation m H (F.weight i)) →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (G : Matrix I (Flat.Layer n T (2*d)) ℂ),
        Gᴴ * G = Strip.Flat.layer β n T (2*d) →
        ‖operator β F T d h G‖ ≤
          Real.exp ((h+1:ℝ) * (T.val * (2 * (d.val:ℝ) * Strip.Flat.pressure β)) - 600*m)

def Estimate : Prop :=
  ∀ H : ℕ, 0 < H → ∃ J : ℕ, 0 < J ∧
    ∀ (β : Length.Band) (T d : ℕ+) (h D E q₁ q₂ R m n : ℕ), 0 < m → J*m ≤ R →
      Geometry T d h D E q₁ q₂ R →
      ∀ a : ℝ, Strip.Band.Price β n (2*m) (2*T.val) a →
        (T.val:ℝ) * (2*d.val) * (2*(h+1)) * (a - Strip.Flat.pressure β) ≤ m →
        Bound β n H m T d h D E R

/-- Fix the frequency order and periods first. The angular resolution
can then be chosen before the insertions, virtual legs and filters. -/
theorem Estimate.eventual (he : Estimate) (H : ℕ) (hH : 0 < H) :
    ∃ J : ℕ, 0 < J ∧ ∀ C : ℕ, 0 < C → ∀ᶠ m : ℕ in atTop,
      ∀ (β : Length.Band) (T d : ℕ+) (h D E q₁ q₂ R : ℕ), J*m ≤ R → T.val ≤ C*m →
        Geometry T d h D E q₁ q₂ R → ∀ᶠ n in atTop, Bound β n H m T d h D E R := by
  obtain ⟨J,hJ,h⟩ := he H hH
  refine ⟨J,hJ,fun C hC => ?_⟩
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Cylinder.Shape.eventually_width.mp (Strip.Band.price C hC))
  filter_upwards [eventually_ge_atTop u.val,eventually_gt_atTop 0]
    with m hm hm₀ β T d k D E q₁ q₂ R hr ht g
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
  filter_upwards [hu r hru ⟨m,two_mul m⟩ β _ hlow hhigh] with n hn
  refine h β T d k D E q₁ q₂ R m n hm₀ hr g _ hn ?_
  have hx := g.cost m
  rw [add_sub_cancel_left] at hx ⊢
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner
end
