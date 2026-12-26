module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Expense
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Grid

/-! The resampled law at the prescribed time, mesh and cutoffs. Its
entropy cost per vertex is bounded by D times the squared field scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open MeasureTheory Four.Stream
open Regime (C b R)
open Leaf (Side)

variable {N : ℕ+} {V E : Type}
  {G : Graph N V E} {v : E → ℝ} {t : ℝ} {n : ℕ}

def D (β : ℝ) := 3 * (4*β + Fill.cost β + 3)

theorem D_pos {β : ℝ} (hβ : 0 < β) : 0 < D β := by
  have := Fill.cost_pos hβ
  unfold D
  positivity

theorem D_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ D β := (D_pos hβ).le

theorem field (hv : ∀ e, |v e| ≤ t) (e : E) :
    |2*v e| ≤ 2*t := by
  rw [abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (hv e) two_pos.le

theorem valid (r : Regime.Small G.β t) (hv : ∀ e, |v e| ≤ t) (hn : 0 < n) :
    Resample.Valid G v (2*n) (Ito.size (b t) n) (C G.β t) (R G.β t) := by
  have hm : ((2*n:ℕ):ℝ)*Ito.size (b t) n = b t := Ito.time_last (b t) hn
  have hs := Ito.size_pos r.time hn
  refine ⟨fun e => (field hv e).trans (by linarith only [r.half]), hs, ?_, r.center,
    r.radius, Clip.half_le_κ _ hs r.time hm.le r.radius r.cutoff⟩
  rw [hm]
  exact r.short

variable [Fintype V] [Fintype E] [DecidableEq E]

def joint (G : Graph N V E) (v : E → ℝ) (t : ℝ) (n : ℕ) :=
  Resample.joint G v (2*n) (Ito.size (b t) n) (C G.β t) (C G.β t ^ 2) (R G.β t)

def law [DecidableEq V] (G : Graph N V E) (v : E → ℝ) (t : ℝ) (n : ℕ) :=
  Resample.law G v (2*n) (Ito.size (b t) n) (C G.β t) (C G.β t ^ 2) (R G.β t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
