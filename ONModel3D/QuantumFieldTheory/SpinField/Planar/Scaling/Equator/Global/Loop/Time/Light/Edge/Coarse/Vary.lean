module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Result
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter Matrix MeasureTheory Metric
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {s : Finset Bit}

private theorem row_limit (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    Tendsto (fun q : ℕ × ℕ => (i,q)) (W : Filter (ℕ × ℕ)) (mesh (pure i)) := by
  intro S hS
  apply hW
  exact eventually_pure.mp (eventually_mesh.mp hS)

private theorem norm_act_sub (s : Finset Bit) (M N : Matrix (Row s) (Row s) ℂ) (p : Index) :
    ‖act s M p - act s N p‖ ≤ ‖M-N‖ := by
  by_cases hp : s ⊆ Patch.total p
  · rw [act_of_subset M hp,act_of_subset N hp,← regionHom_apply,← regionHom_apply,← map_sub,
      regionHom_apply,norm_onRegion]
  simp [act,hp]

set_option maxHeartbeats 1800000 in
/-- On an ultrafilter row, varying bounded matrices on a fixed region
have a strong finite-wave limit and the same returned whole-plane limit. -/
theorem vary (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (M : ℕ × ℕ → Matrix (Row s) (Row s) ℂ) {C : ℝ} (hM : ∀ q, ‖M q‖ ≤ C) :
    ∃ T : Plane.Whole ν →L[ℂ] Plane.Whole ν, ‖T‖ ≤ C ∧
      ∀ x : Plane.Whole ν,
        Tendsto (fun q => ‖act s (M q) (i,q) (Plane.restrict ν (i,q) x) -
          Plane.restrict ν (i,q) (T x)‖) W (𝓝 0) ∧
        Tendsto (fun q => (Plane.restrict ν (i,q)).adjoint
          (act s (M q) (i,q) (Plane.restrict ν (i,q) x))) W (𝓝 (T x)) := by
  have hm : closedBall (0 : Matrix (Row s) (Row s) ℂ) C ∈ W.map M :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun q => mem_closedBall_zero_iff.mpr (hM q))
  obtain ⟨N,hN,hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (isCompact_closedBall (0 : Matrix (Row s) (Row s) ℂ) C) (W.map M) hm
  have hMN : Tendsto M W (𝓝 N) := hlim
  obtain ⟨T,hT,hT'⟩ := representation hν s N
  refine ⟨T,hT.trans (mem_closedBall_zero_iff.mp hN),fun x => ?_⟩
  have hrow := row_limit i hW
  have hfixed := (hT' (pure i) x).comp hrow
  have herr : Tendsto (fun q => ‖M q - N‖ * ‖x‖) W (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using (hMN.sub (tendsto_const_nhds (x := N))).norm.mul
      (tendsto_const_nhds (x := ‖x‖))
  have ha : Tendsto (fun q => ‖act s (M q) (i,q) (Plane.restrict ν (i,q) x) -
      Plane.restrict ν (i,q) (T x)‖) W (𝓝 0) := by
    have hs := herr.add hfixed
    rw [zero_add] at hs
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hs
    change ‖act s (M q) (i,q) (Plane.restrict ν (i,q) x) - Plane.restrict ν (i,q) (T x)‖ ≤
      ‖M q - N‖ * ‖x‖ + ‖act s N (i,q) (Plane.restrict ν (i,q) x) -
        Plane.restrict ν (i,q) (T x)‖
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (act s N (i,q) (Plane.restrict ν (i,q) x)) _).trans (add_le_add ?_ le_rfl)
    rw [← sub_apply]
    exact ((act s (M q) (i,q) - act s N (i,q)).le_opNorm _).trans
      (mul_le_mul (norm_act_sub s (M q) N (i,q)) (restrict_le (i,q) x)
        (norm_nonneg _) (norm_nonneg _))
  refine ⟨ha,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hback := (tendsto_iff_norm_sub_tendsto_zero.mp (Plane.return_limit hν (pure i) (T x))).comp hrow
  have hs := ha.add hback
  rw [zero_add] at hs
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hs
  let P := Plane.restrict ν (i,q)
  change ‖P.adjoint (act s (M q) (i,q) (P x)) - T x‖ ≤
    ‖act s (M q) (i,q) (P x) - P (T x)‖ + ‖P.adjoint (P (T x)) - T x‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.adjoint (P (T x))) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (P.adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Plane.back_bound ν (i,q)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
