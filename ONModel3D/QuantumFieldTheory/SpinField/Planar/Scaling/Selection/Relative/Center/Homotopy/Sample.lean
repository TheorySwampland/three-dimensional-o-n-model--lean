module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Limit
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Reading a velocity at finitely many radii

Each of the supporting radii is chosen once. Their interpolation
works before and after passing to a limit in a weaker topology. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Radial

open Filter Finset
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {f : ℝ → E}

/-- The weak derivative is a finite combination of true samples.
The weights work for every path of the chosen degree. -/
theorem velocity_read (n : ℕ) (t : ℝ) :
    ∃ w : Fin (n+1) → ℝ, ∀ {f : ℝ → E}, Radial n f →
      Center.velocity f t = ∑ i, w i • f (Quadrature.node n i) := by
  obtain ⟨w,hw⟩ := interpolate n E
  let c (k : ℕ) := (k:ℝ)*t^(k-1)
  refine ⟨fun i => ∑ k ∈ range (n+1), c k * w k i,?_⟩
  intro g hg
  apply HasVelocity.eq
  intro φ
  have hr (s : ℝ) : φ (g s) =
      ∑ k ∈ range (n+1), s^k * φ (∑ i, w k i • g (Quadrature.node n i)) := by
    rw [hw hg s,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [hr,Finset.sum_smul,mul_smul]
  rw [sum_comm]
  simp_rw [← Finset.smul_sum,map_sum,map_smul,smul_eq_mul]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pow k t).mul_const (∑ i, w k i * φ (g (Quadrature.node n i)))

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
  {ι : Type*} {l : Filter ι} {u : ι → ℝ → E}

theorem velocity_nodes (h : ∀ᶠ i in l, Radial n (u i)) (hf : Radial n f)
    (hT : ∀ j, Tendsto (fun i => u i (Quadrature.node n j)) l
      (𝓝 (f (Quadrature.node n j)))) (t : ℝ) :
    Tendsto (fun i => Center.velocity (u i) t) l (𝓝 (Center.velocity f t)) := by
  obtain ⟨w,hw⟩ := velocity_read (E := E) n t
  rw [hw hf]
  exact (tendsto_finsetSum _ (fun i _ => (hT i).const_smul (w i))).congr'
    (h.mono fun _ hi => (hw hi).symm)

theorem velocity_limit [l.NeBot] [T2Space E] (h : ∀ i, Radial n (u i))
    (ht : ∀ t, Tendsto (fun i => u i t) l (𝓝 (f t))) (t : ℝ) :
    Tendsto (fun i => Center.velocity (u i) t) l (𝓝 (Center.velocity f t)) :=
  velocity_nodes (Eventually.of_forall h) (limit h ht) (fun _ => ht _) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center.Radial
