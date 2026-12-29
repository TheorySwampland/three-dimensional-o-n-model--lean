module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exterior radial vector is the ordinary integral of the
Kelvin point words against the original outer densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer

open Critical MeasureTheory Filter Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window (Block)
open Stress.Insertion.Radial (Good state state_smooth external exterior_ne scale_smooth
  inv_continuousAt)
open Stress.Shear.Net.Window (radial exterior_inner)
open Stress.Shear.Positive (outside)
open Metric
open scoped Topology RealInnerProductSpace Classical

variable {n : ℕ} {x : Config 2 n} {δ Δ ε : ℝ} {K : Critical.Interaction.Kernel 2}

theorem continuous (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hi : Function.Injective x) (ho : ∀ i, 1 < radius (x i)) :
    ContinuousAt (outside K Δ l) x := by
  let p (y : Config 2 n) := inversion ∘ y
  have hp : Good (p x) := (external l hi ho).good
  have hd : ContinuousAt p x := continuousAt_pi.mpr fun i =>
    (inv_continuousAt (exterior_ne ho i)).comp (f := fun z : Config 2 n => z i)
      (continuous_apply i).continuousAt
  exact ((scale_smooth hp Δ Finset.univ).continuousAt.comp hd).smul
    ((state_smooth hc l hp).continuousAt.comp hd)

theorem exterior (hd : 0 < δ)
    (hx : ∀ y ∈ closedBall x δ, Function.Injective y ∧ ∀ i, 1 < radius (y i))
    (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (hf : ∀ i, ∀ y ∈ tsupport ⇑(f i), dist y (x i) ≤ δ) :
    Stress.Shear.Net.Window.Exterior (Block.mk n l f) := by
  refine ⟨fun i => (isCompact_closedBall (x i) δ).of_isClosed_subset
    (isClosed_tsupport _) (fun _ hy => hf i _ hy),?_,?_⟩
  · intro i y hy
    let z : Config 2 n := fun k => if k = i then y else x k
    have hz : z ∈ closedBall x δ := by
      rw [mem_closedBall,dist_pi_le_iff hd.le]
      intro k
      by_cases h : k = i
      · subst k
        simpa only [z,ite_true] using hf i y hy
      simp [z,h,hd.le]
    simpa only [z,ite_true] using (hx z hz).2 i
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  let z : Config 2 n := fun k => if k = i ∨ k = j then y else x k
  have hz : z ∈ closedBall x δ := by
    rw [mem_closedBall,dist_pi_le_iff hd.le]
    intro k
    by_cases h : k = i ∨ k = j
    · rw [show z k = y by simp [z,h]]
      rcases h with rfl | rfl
      · exact hf _ y hi
      exact hf _ y hj
    simp only [z,ite_eq_right h,dist_self,hd.le]
  exact hij ((hx z hz).1 (show z i = z j by simp [z]))

theorem integrable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {a : Block} (ha : Stress.Shear.Net.Window.Exterior a) :
    Integrable (fun y : Config 2 a.n => (∏ i, a.f i (y i)) • outside K Δ a.l y) := by
  let w (y : Config 2 a.n) := ∏ i, a.f i (y i)
  have hw : Continuous w :=
    continuous_finsetProd _ fun i _ => (a.f i).continuous.comp (continuous_apply i)
  have h : IsCompact {y : Config 2 a.n | ∀ i, y i ∈ tsupport ⇑(a.f i)} :=
    isCompact_pi_infinite (s := fun i => tsupport ⇑(a.f i)) ha.compact
  have hs : tsupport w ⊆ {y | ∀ i, y i ∈ tsupport ⇑(a.f i)} := by
    refine closure_minimal ?_ h.isClosed
    intro y hy i
    exact subset_tsupport _ (Function.mem_support.mpr
      (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ _)))
  have ht : HasCompactSupport w := h.of_isClosed_subset (isClosed_tsupport _) hs
  have hu : Integrable (fun y => w y • outside K Δ a.l y) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_) ht.smul_right
    intro y hy
    have hm := hs (tsupport_smul_subset_left w (outside K Δ a.l) hy)
    refine hw.continuousAt.smul (continuous hc _ ?_ fun i => ha.outer i _ (hm i))
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (ha.separate hne) (hm i) (he.symm ▸ hm j)
  exact hu

theorem vector (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {a : Block} (ha : Stress.Shear.Net.Window.Exterior a) :
    radial K Δ (a.invert Δ) =
      ∫ y : Config 2 a.n, (∏ i, a.f i (y i)) • outside K Δ a.l y := by
  refine ext_inner_left ℝ fun v => ?_
  rw [exterior_inner hc v ha]
  simpa only [Stress.Shear.Net.Window.mass,innerSL_apply_apply,real_inner_smul_right]
    using (innerSL ℝ v).integral_comp_comm (integrable hc ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer
end
