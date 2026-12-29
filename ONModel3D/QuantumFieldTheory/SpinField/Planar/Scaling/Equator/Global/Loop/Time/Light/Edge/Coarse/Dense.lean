module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter MeasureTheory
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Light.Plane (Whole atom)
open scoped Topology InnerProductSpace NNReal

variable (ν : ProbabilityMeasure Config)

private theorem scalar_of_atoms (F : ℕ → Whole ν →L[ℂ] ℂ) (L : Whole ν →L[ℂ] ℂ)
    {K : ℝ} (hK : ∀ n, ‖F n‖ ≤ K)
    (h : ∀ (s : Finset Bit) (z : Row s),
      Tendsto (fun n => F n (atom ν z)) atTop (𝓝 (L (atom ν z)))) (x : Whole ν) :
    Tendsto (fun n => F n x) atTop (𝓝 (L x)) := by
  let C : ℝ≥0 := ⟨K, (norm_nonneg (F 0)).trans (hK 0)⟩
  have he : Equicontinuous (fun n y => F n y) :=
    (LipschitzWith.uniformEquicontinuous _ C
      (fun n => (F n).lipschitzWith.weaken (show ‖F n‖₊ ≤ C from hK n))).equicontinuous
  let R : Submodule ℂ (Whole ν) :=
    { carrier := {y | Tendsto (fun n => F n y) atTop (𝓝 (L y))}
      zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero,tendsto_const_nhds]
      add_mem' := by
        intro y z hy hz
        simpa only [Set.mem_ofPred_eq,map_add] using (show Tendsto (fun n => F n y) atTop
          (𝓝 (L y)) from hy).add (show Tendsto (fun n => F n z) atTop (𝓝 (L z)) from hz)
      smul_mem' := by
        intro c y hy
        simpa only [Set.mem_ofPred_eq,map_smul] using
          (show Tendsto (fun n => F n y) atTop (𝓝 (L y)) from hy).const_smul c }
  have hc : IsClosed (R : Set (Whole ν)) := he.isClosed_setOfPred_tendsto L.continuous
  let D : Set (Whole ν) := {v | ∃ (s : Finset Bit) (z : Row s), atom ν z = v}
  have hspan : (Submodule.span ℂ D).topologicalClosure ≤ R := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨s,z,rfl⟩
    exact h s z
  have hd : (Submodule.span ℂ D).topologicalClosure = ⊤ := Plane.atom_dense ν
  rw [hd] at hspan
  exact hspan (Submodule.mem_top (x := x))

set_option maxHeartbeats 1000000 in
/-- A uniformly bounded sequence of whole-plane operators converges weakly
if the matrix elements converge on finite cylinder vectors on both sides. -/
theorem weak_of_atoms (T : Whole ν →L[ℂ] Whole ν) (Tn : ℕ → Whole ν →L[ℂ] Whole ν)
    {K : ℝ} (hK : ∀ n, ‖Tn n‖ ≤ K)
    (h : ∀ (s : Finset Bit) (z : Row s) (t : Finset Bit) (w : Row t),
      Tendsto (fun n => ⟪atom ν z,Tn n (atom ν w)⟫_ℂ) atTop (𝓝 ⟪atom ν z,T (atom ν w)⟫_ℂ))
    (x y : Whole ν) : Tendsto (fun n => ⟪x,Tn n y⟫_ℂ) atTop (𝓝 ⟪x,T y⟫_ℂ) := by
  have hK₀ : 0 ≤ K := (norm_nonneg (Tn 0)).trans (hK 0)
  have bound (n : ℕ) (v : Whole ν) : ‖Tn n v‖ ≤ K * ‖v‖ :=
    ((Tn n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))
  have hright {s : Finset Bit} (z : Row s) (v : Whole ν) :
      Tendsto (fun n => ⟪atom ν z,Tn n v⟫_ℂ) atTop (𝓝 ⟪atom ν z,T v⟫_ℂ) := by
    refine scalar_of_atoms ν (fun n => (innerSL ℂ (atom ν z)).comp (Tn n))
      ((innerSL ℂ (atom ν z)).comp T) (K := ‖atom ν z‖ * K) ?_ (h s z) v
    intro n
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hK₀) fun q => ?_
    change ‖⟪atom ν z,Tn n q⟫_ℂ‖ ≤ (‖atom ν z‖ * K) * ‖q‖
    exact (norm_inner_le_norm (𝕜 := ℂ) (atom ν z) (Tn n q)).trans
      ((mul_le_mul_of_nonneg_left (bound n q) (norm_nonneg (atom ν z))).trans_eq
        (mul_assoc _ _ _).symm)
  have conj_swap (u v : Whole ν) : star ⟪u,v⟫_ℂ = ⟪v,u⟫_ℂ :=
    inner_conj_symm (𝕜 := ℂ) v u
  have hleft : Tendsto (fun n => ⟪Tn n y,x⟫_ℂ) atTop (𝓝 ⟪T y,x⟫_ℂ) := by
    refine scalar_of_atoms ν (fun n => innerSL ℂ (Tn n y)) (innerSL ℂ (T y))
      (K := K * ‖y‖) ?_ ?_ x
    · intro n
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK₀ (norm_nonneg _)) fun q => ?_
      exact (norm_inner_le_norm (𝕜 := ℂ) (Tn n y) q).trans
        (mul_le_mul_of_nonneg_right (bound n y) (norm_nonneg _))
    intro s z
    change Tendsto (fun n => ⟪Tn n y,atom ν z⟫_ℂ) atTop (𝓝 ⟪T y,atom ν z⟫_ℂ)
    simpa only [conj_swap] using (hright z y).star
  simpa only [conj_swap] using hleft.star

/-- The finite cylinder matrix elements determine a whole-plane operator. -/
theorem ext {S T : Whole ν →L[ℂ] Whole ν}
    (h : ∀ (s : Finset Bit) (z : Row s) (t : Finset Bit) (w : Row t),
      ⟪atom ν z,S (atom ν w)⟫_ℂ = ⟪atom ν z,T (atom ν w)⟫_ℂ) : S = T := by
  have he (x y : Whole ν) : ⟪x,S y⟫_ℂ = ⟪x,T y⟫_ℂ := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (weak_of_atoms ν T (fun _ => S) (K := ‖S‖) (fun _ => le_rfl) ?_ x y)
    intro s z t w
    rw [h s z t w]
    exact tendsto_const_nhds
  apply ContinuousLinearMap.ext
  intro y
  have hz : ⟪S y - T y,S y - T y⟫_ℂ = 0 := by rw [inner_sub_right,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
