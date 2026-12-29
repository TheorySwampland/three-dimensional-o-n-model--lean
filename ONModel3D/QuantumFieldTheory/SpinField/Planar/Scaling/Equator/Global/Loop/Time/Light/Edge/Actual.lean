module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A limiting fixed-digit matrix on a lattice row -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory Metric
open scoped Topology Matrix.Norms.L2Operator
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} {s : Finset Bit}

attribute [local irreducible] Plane.restrict

set_option maxHeartbeats 1800000 in
/-- The strong row approximation is realized by the genuine reading of a
matrix in the original fixed-digit algebra. -/
theorem actual (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (M : ℕ × ℕ → Matrix (Row s) (Row s) ℂ) {C : ℝ} (hM : ∀ q, ‖M q‖ ≤ C) :
    ∃ N : Matrix (Row s) (Row s) ℂ, ‖N‖ ≤ C ∧
      ∀ x : Plane.Whole ν, Tendsto (fun q : ℕ × ℕ =>
        ‖Coarse.act s (M q) (i, q) (Plane.restrict ν (i, q) x) -
          Plane.restrict ν (i, q) (digit hν s N x)‖) W (𝓝 0) := by
  have hm : closedBall (0 : Matrix (Row s) (Row s) ℂ) C ∈ W.map M :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun q => mem_closedBall_zero_iff.mpr (hM q))
  obtain ⟨N, hN, hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (isCompact_closedBall (0 : Matrix (Row s) (Row s) ℂ) C) (W.map M) hm
  have hMN : Tendsto M W (𝓝 N) := hlim
  refine ⟨N, mem_closedBall_zero_iff.mp hN, fun x => ?_⟩
  have hfixed := (digit_strong hν s N (pure i) x).comp (eventually_row hW i)
  have herr : Tendsto (fun q => ‖M q - N‖ * ‖x‖) W (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hMN.sub (tendsto_const_nhds (x := N))).norm).mul_const ‖x‖
  have hsum := herr.add hfixed
  rw [zero_add] at hsum
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hsum
  filter_upwards [eventually_bits hW s i] with q hq
  let R := Plane.restrict ν (i, q)
  let F := Coarse.act s (M q) (i, q)
  let G := Coarse.act s N (i, q)
  change ‖F (R x) - R (digit hν s N x)‖ ≤
    ‖M q - N‖ * ‖x‖ + ‖G (R x) - R (digit hν s N x)‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (G (R x)) _).trans (add_le_add ?_ le_rfl)
  have hdiff : ‖F - G‖ = ‖M q - N‖ := by
    dsimp only [F, G]
    rw [Coarse.act_of_subset (M q) hq, Coarse.act_of_subset N hq,
      ← regionHom_apply, ← regionHom_apply, ← map_sub, regionHom_apply, norm_onRegion]
  change ‖(F - G) (R x)‖ ≤ _
  exact ((F - G).le_opNorm (R x)).trans (mul_le_mul hdiff.le
    (Coarse.restrict_le (i, q) x) (norm_nonneg (R x)) (norm_nonneg (M q - N)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
