module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Determine

/-! An identity of normal averages is linear in bounded test functions and survives uniformly bounded pointwise convergence. Record the algebra of its multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network
open scoped Classical Topology

variable {Ω : Type}

def Stable (P : Set (Ω → ℝ)) :=
  ∀ (u : ℕ → Ω → ℝ) (f : Ω → ℝ) (C : ℝ), (∀ n, u n ∈ P) →
    (∀ n x, |u n x| ≤ C) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) → f ∈ P

structure Tests (Ω : Type) where
  space : Submodule ℝ (Ω → ℝ)
  stable : Stable (space : Set (Ω → ℝ))
  bounded : ∀ f ∈ space, ∃ C, ∀ x, |f x| ≤ C

namespace Tests

variable (P : Tests Ω)

def action : Subalgebra ℝ (Ω → ℝ) where
  carrier := {f | ∀ g ∈ P.space, f * g ∈ P.space}
  mul_mem' {x y} hx hy g hg := by
    rw [mul_assoc]
    exact hx _ (hy g hg)
  one_mem' g hg := by rwa [one_mul]
  add_mem' {x y} hx hy g hg := by
    rw [add_mul]
    exact P.space.add_mem (hx g hg) (hy g hg)
  zero_mem' g _ := by rw [zero_mul]; exact P.space.zero_mem
  algebraMap_mem' c g hg := P.space.smul_mem c hg

theorem act {f g : Ω → ℝ} (hf : f ∈ P.action) (hg : g ∈ P.space) :
    f*g ∈ P.space := hf _ hg

theorem action_stable : Stable (P.action : Set (Ω → ℝ)) := by
  intro u f C hu hb ht g hg
  obtain ⟨B,hB⟩ := P.bounded _ hg
  refine P.stable (fun n => u n * g) (f * g) (C * B)
    (fun n => P.act (hu n) hg) (fun n x => ?_) (fun x => (ht x).mul_const _)
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hb n x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hb n x))

theorem const (c : ℝ) : (fun _ => c) ∈ P.action :=
  P.action.algebraMap_mem c

end Tests

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
