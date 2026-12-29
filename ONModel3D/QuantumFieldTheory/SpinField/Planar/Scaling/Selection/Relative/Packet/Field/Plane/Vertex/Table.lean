module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Join
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Compact domination of the individual windows gives convergence
in the ambient second moment for their full product, including
coincident or overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Stress.Shear.Net.Window (moment density mass)
open Stress.Shear.Net.Law (color)

variable {n : ℕ} {f g : ℕ → Fin n → RealTest} {u v : Fin n → RealTest}

structure Converges (f : ℕ → Fin n → RealTest) (u : Fin n → RealTest) : Prop where
  compact : ∀ i, HasCompactSupport ⇑(u i)
  each : ∀ j i, HasCompactSupport ⇑(f j i)
  limit : ∀ i y, Tendsto (fun j => f j i y) atTop (𝓝 (u i y))
  bound : ∃ b : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(b i)) ∧
    ∀ j i y, |f j i y| ≤ |b i y|

theorem constant (hu : ∀ i, HasCompactSupport ⇑(u i)) : Converges (fun _ => u) u :=
  ⟨hu,fun _ => hu,fun _ _ => tendsto_const_nhds,u,hu,fun _ _ _ => le_rfl⟩

theorem table_pair (l : Fin n → Fin 2) (hf : Converges f u) (hg : Converges g v) :
    Tendsto (fun j => ⟪color s.regular.products l (f j),color s.regular.products l (g j)⟫)
      atTop (𝓝 ⟪color s.regular.products l u,color s.regular.products l v⟫) := by
  have hh (j) := moment s.regular.products s.moments l (hf.each j) l (hg.each j)
  simp_rw [← (fun j => (hh j).2),← (moment s.regular.products s.moments l hf.compact l hg.compact).2]
  obtain ⟨a,ha,hab⟩ := hf.bound
  obtain ⟨b,hb,hbb⟩ := hg.bound
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖density (normalizedKernel Q) l a l b p‖)
    (Eventually.of_forall fun j => (hh j).1.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun p => ?_)
    (moment s.regular.products s.moments l ha l hb).1.norm (Eventually.of_forall fun p => ?_)
  · simp only [density,norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
    · simp only [mass,Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hab j i _)
    simp only [mass,Real.norm_eq_abs,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hbb j i _)
  simp only [density,mass]
  exact Tendsto.const_mul _ ((tendsto_finsetProd _ fun i _ => hf.limit i _).mul
    (tendsto_finsetProd _ fun i _ => hg.limit i _))

theorem table (l : Fin n → Fin 2) (hf : Converges f u) :
    Tendsto (fun j => color s.regular.products l (f j)) atTop (𝓝 (color s.regular.products l u)) := by
  let U := color s.regular.products l u
  have ht := ((table_pair s l hf hf).sub
    ((table_pair s l hf (constant hf.compact)).const_mul 2)).add_const (‖U‖^2)
  rw [real_inner_self_eq_norm_sq,show ‖color s.regular.products l u‖^2 -
    2*‖color s.regular.products l u‖^2 + ‖U‖^2 = 0 by unfold U; ring] at ht
  simp only [real_inner_self_eq_norm_sq] at ht
  have he : Tendsto (fun j => ‖color s.regular.products l (f j)-U‖^2) atTop (𝓝 0) :=
    ht.congr fun j => (norm_sub_sq_real _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
