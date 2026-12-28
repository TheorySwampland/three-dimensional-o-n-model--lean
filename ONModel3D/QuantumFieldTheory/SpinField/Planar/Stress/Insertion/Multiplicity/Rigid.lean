module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Zero force and torque on every separated collection of magnetic
points. A common magnification works on the support of the gradient
and the cutoff may take a different constant by each magnetic point. -/

open Stress.Visible.Spin

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}

def RigidZero (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (V : Family (Space G Δ)) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ g : RealTest, HasCompactSupport ⇑g → (∀ i, ∀ᶠ x in 𝓝 (y i), g x = g (y i)) →
    ∀ R : Tensor, R.transpose = -R → ∀ (v : Point 2) (r : ℝ), 0 < r →
    (∀ x a, wardPartial ℝ a g x ≠ 0 → ∀ i, 1 < radius (magnify r (x,y) i)) →
    (∫ x, ∑ a, ∑ b, Multiple.Expansion.measure G Δ l r x y (V a b) *
      (R.mulVec x b + v b) * wardPartial ℝ a g x) = 0

def WeakDivergence (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (V : Family (Space G Δ)) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ g : RealTest, HasCompactSupport ⇑g → ∀ r : ℝ, 0 < r →
    (∀ x ∈ tsupport ⇑g, ∀ i, 1 < radius (magnify r (x,y) i)) →
    ∀ b, (∫ x, ∑ a, Multiple.Expansion.measure G Δ l r x y (V a b) *
      wardPartial ℝ a g x) = 0

theorem RigidZero.weak (h : RigidZero G Δ V) : WeakDivergence G Δ V := by
  intro n l y hy g hg r hr hd b
  have he (i) : ∀ᶠ x in 𝓝 (y i), g x = g (y i) := by
    have hn : y i ∉ tsupport ⇑g := by
      intro hm
      have hi := hd (y i) hm i
      norm_num [magnify,radius] at hi
    filter_upwards [(isClosed_tsupport ⇑g).isOpen_compl.mem_nhds hn] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).trans
      (image_eq_zero_of_notMem_tsupport hn).symm
  have hs (x a) (ha : wardPartial ℝ a g x ≠ 0) : x ∈ tsupport ⇑g := by
    by_contra hx
    apply ha
    rw [wardPartial_apply,fderiv_of_notMem_tsupport ℝ hx]
    rfl
  have hf := h l y hy g hg he 0 (by simp) (axis b) r hr fun x a ha => hd x (hs x a ha)
  simpa [axis,Pi.single_apply,ite_mul,mul_ite] using hf

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
