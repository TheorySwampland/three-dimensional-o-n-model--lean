module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smoothing the magnetic point words strictly inside the punctured
unit ball. Distinct supports keep the vector integral in the smooth
part of the radial kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Insertion.Radial (Space state Good state_smooth inner_state vector)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

/-- Mutually separated smooth test windows in the punctured unit ball. -/
structure Valid (f : Fin n → RealTest) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(f i)
  inside : ∀ i, ∀ y ∈ tsupport ⇑(f i), y ≠ 0 ∧ radius y < 1
  disjoint : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))

structure Word where
  n : ℕ
  l : Fin n → Fin 2
  f : Fin n → RealTest
  valid : Valid f

def window (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) : Space G Δ :=
  ∫ y : Config 2 n, (∏ i, f i (y i)) • state G Δ l y

def Word.vector (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (w : Word) : Space G Δ :=
  window G Δ w.l w.f

theorem Valid.good (hf : Valid f) {x : Config 2 n}
    (hx : ∀ i, x i ∈ tsupport ⇑(f i)) : Good x := by
  refine ⟨?_, fun i => (hf.inside i _ (hx i)).1, fun i => (hf.inside i _ (hx i)).2⟩
  intro i j he
  by_contra hne
  exact Set.disjoint_left.mp (hf.disjoint hne) (hx i) (he.symm ▸ hx j)

theorem Valid.support (hf : Valid f) :
    tsupport (fun y : Config 2 n => ∏ i, f i (y i)) ⊆
      {y | ∀ i, y i ∈ tsupport ⇑(f i)} := by
  have hc := isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf.compact
  refine closure_minimal ?_ hc.isClosed
  intro y hy i
  exact subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ _)))

theorem integrable (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hf : Valid f) :
    Integrable (fun y : Config 2 n => (∏ i, f i (y i)) • state G Δ l y) := by
  have ht : HasCompactSupport (fun y : Config 2 n => ∏ i, f i (y i)) :=
    (isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hf.compact).of_isClosed_subset
      (isClosed_tsupport _) hf.support
  have hp : Continuous (fun y : Config 2 n => ∏ i, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport ?_) ht.smul_right
  intro y hy
  have hm := hf.support (tsupport_smul_subset_left
    (fun z : Config 2 n => ∏ i, f i (z i)) (state G Δ l) hy)
  exact hp.continuousAt.smul (state_smooth hc l (hf.good hm)).continuousAt

theorem inner_window (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hf : Valid f) (v : Space G Δ) :
    ⟪v, window G Δ l f⟫ = ∫ y : Config 2 n, (∏ i, f i (y i)) * ⟪v, state G Δ l y⟫ := by
  have h := (innerSL ℝ v).integral_comp_comm (integrable hc l hf)
  simpa only [window, innerSL_apply_apply, real_inner_smul_right] using h.symm

theorem window_inner (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hf : Valid f) (v : Space G Δ) :
    ⟪window G Δ l f, v⟫ = ∫ y : Config 2 n, (∏ i, f i (y i)) * ⟪state G Δ l y, v⟫ := by
  simpa only [real_inner_comm v] using inner_window hc l hf v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
