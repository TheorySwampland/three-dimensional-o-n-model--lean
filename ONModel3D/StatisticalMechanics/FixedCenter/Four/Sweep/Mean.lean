module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Radial

/-! The mean defect can be bounded before selecting the entrance event.
The tower property returns the unconditional weak anisotropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

theorem mean_gap (hab : a ≠ b) (P : Plan T R) (j : Fin R) (c : Fin N) :
    avg H P (prediction hab H P j Sum.inr (gap b c)) = bias β a b c k s h := by
  have hH := Variance.continuous_dyadic β a b k s h
  refine Eq.trans ?_ (avg_const P hH (bias β a b c k s h))
  unfold avg
  refine congrArg ((Fintype.card T : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun ω _ => congrArg (pathMass P.p ω * ·) ?_)
  have hc : Continuous (fun τ : Vertex T → Spin N => gap b c (τ (.inr i))) :=
    (continuous_gap b c).comp (continuous_apply _)
  unfold prediction
  rw [Record.mean_adapted hab hH hc (adapted_pre hab H P ω _) (levels_pre hab H P ω _ hH),
    LayerBridge.Capacity.mean_const hH]
  exact Compare.mean_pendant_site β (dyadicProjection k) s h a b i (gap b c)

theorem Input.mean (hi : Input hab H P j B) (hB : 0 ≤ B)
    (hβ : 0 < β) (hca : c ≠ a) (hcb : c ≠ b) (p : Pressure.Window β a b k u s h)
    (hP : P.Valid) (hg : bias β a b c k s h ≤ u ^ 5)
    (hv : intensity hab H P j ≤ v) :
    avg H P (fun i ω σ => entrance hab H P j i ω σ * z hab H P j c i ω σ) ≤
      u ^ 5 + 2 * (payment N s h B + v) := by
  have hH := Variance.continuous_dyadic β a b k s h
  have hw := Stage.entry_weight hab hH P j
  have h1 := tame_prediction hab H P j hH Sum.inr (continuous_gap b c)
  have h2 := tame_prediction hab H P j hH Sum.inr (Compare.continuous_coordinate c)
  have h0 (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) : 0 ≤ z hab H P j c i ω σ :=
    (Scan.bounds hβ hab hca.symm hcb.symm p P j i ω σ).2.2.2
  refine le_trans (avg_mono_nonneg hH hP
    (fun i ω σ => mul_nonneg (hw.nonneg i ω σ) (h0 i ω σ))
    (fun i ω => (h1 i ω).add ((h2 i ω).sq.const_mul 2))
    (fun i ω σ => mul_le_of_le_one_left (h0 i ω σ) (hw.le_one _ _ _))) ?_
  rw [avg_add P hH h1 (fun i ω => (h2 i ω).sq.const_mul 2), mean_gap, avg_const_mul]
  exact add_le_add hg (mul_le_mul_of_nonneg_left
    (hi.all_outside hB p hP hca hv) (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
