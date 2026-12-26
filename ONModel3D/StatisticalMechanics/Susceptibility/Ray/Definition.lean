module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition

/-! The finite XY phase comparison, using a single transverse component on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

open Finset
open Stiffness.Slab (kernel)

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J A : E → ℝ} {w : V → ℝ}

def T (u v : E → V) (J : E → ℝ) (w : V → ℝ) :=
  kernel (N := 2) 0 1 u v J w

def total (K : V → V → ℝ) (w : V → ℝ) :=
  ∑ x, ∑ y, w x * w y * K x y

def form (K : V → V → ℝ) (w f : V → ℝ) :=
  ∑ x, ∑ y, w x * w y * K x y * (f x - f y)^2

def Estimate (C : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (u v : E → V)
    {J A : E → ℝ} {w : V → ℝ} {h : ℝ},
    (∀ e, 0 ≤ J e) → (∀ e, J e ≤ A e) →
    (∀ x, 0 ≤ w x) → (∀ x, w x ≤ h) → 0 < h → ∀ f : V → ℝ,
    form (T u v J 0) w f ≤
      C * (1 + total (T u v J 0) w) * form (T u v A (fun _ => h)) (fun _ => h) f

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
