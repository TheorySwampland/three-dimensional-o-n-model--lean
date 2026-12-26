module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Load

/-! The normalization of the old external legs is independent of the
additional probes. Each probe carries two spin units, and each old
negative leg retains its own radius factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica Filter
open Free (Legs)

def probeCost (T : ℝ) (P N : Legs) :=
  Real.exp (4 * Layer.cap T ^ 2) * Probe.fee (P.length + N.length) *
    Layer.growth (Layer.cap T) ^ (P.length + N.length)

def probeUnit (T L : ℝ) := Layer.growth (Layer.cap T) * 32 * L

theorem scaled_testCost_at (z : UnitFn) (Γ : Gauge) (T : ℝ) (n : ℕ) (b : Site → ℝ) (P N : Legs) :
    spinUnit z n ^ (P.length + N.length) *
      Layer.testCost T P N (fun _ => leftUnit z n) (budgetAt z Γ n b) =
        probeCost T P N * massAt Γ b P N := by
  rw [Layer.testCost,probeCost,← scaled_load_at z Γ n b P N]
  ac_rfl

theorem scaled_testCost (z : UnitFn) (Δ T : ℝ) (n : ℕ) (b : Site → ℝ) (P N : Legs) :
    spinUnit z n ^ (P.length + N.length) *
      Layer.testCost T P N (fun _ => leftUnit z n) (budget z Δ n b) =
        probeCost T P N * mass Δ b P N :=
  scaled_testCost_at z (homogeneous Δ) T n b P N

theorem scaled_testUnit (z : UnitFn) (n : ℕ) (T L : ℝ) :
    spinUnit z n * Layer.testUnit T (leftUnit z n * L) = probeUnit T L := by
  rw [Layer.testUnit,probeUnit,← spinUnit_mul_leftUnit z n]
  ac_rfl

theorem probeCost_pos {T : ℝ} (hT : 0 ≤ T) (P N : Legs) : 0 < probeCost T P N := by
  have h := Layer.growth_pos (show 0 ≤ Layer.cap T from
    mul_nonneg (sq_nonneg _) hT)
  unfold probeCost Probe.fee
  positivity

theorem probeUnit_pos {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) : 0 < probeUnit T L :=
  mul_pos (mul_pos (Layer.growth_pos (show 0 ≤ Layer.cap T from
    mul_nonneg (sq_nonneg _) hT)) (by norm_num)) hL

variable {K : Type} [Fintype K] [LinearOrder K] {Δ C M T η : ℝ}
  {r : K → ℝ} {D : K → Zone} {t : K → ℝ}

/-- With positive doses the signed expression itself is the positive
family on every sufficiently fine mesh. -/
theorem PlanAt.fields_nonneg {Γ : Gauge} (hp : PlanAt Γ C M T η r D t) (z : UnitFn) (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ fields D z n t := by
  change ∀ᶠ n : ℕ in atTop, ∀ j, 0 ≤ (D j).dose z n (t j)
  refine eventually_all.mpr fun j => ?_
  filter_upwards [(D j).in_region (hp.profile j).width] with n hn
  exact (D j).dose_nonneg_of z (fun i hi => ((hp.profile j).shape _ (hn i hi)).1) (ht j)

theorem Plan.fields_nonneg (hp : Plan Δ C M T η r D t) (z : UnitFn) (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ fields D z n t :=
  hp.general.fields_nonneg z ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
