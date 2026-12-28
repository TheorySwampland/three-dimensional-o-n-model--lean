module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Kernel

/-! Dyadic differences with an unmodified table at all resolutions
finer than the chosen trial. The first active difference accounts
for the entire transition from the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}

variable {t : ℕ}

theorem detail_eq (ν : State) (r d : ℕ) (o : Site) (b s : ℕ) (σ : SpinConfiguration 2) :
    detail ν r d o b s s σ = 0 := by simp [detail]

theorem detail_triangle (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) (σ : SpinConfiguration 2) :
    detail ν r d o b s t σ ≤ detail ν r d o b s 1 σ + detail ν r d o b t 1 σ := by
  have hi (k : ℕ) : Integrable
      (fun y => |smooth ν r d o b k (σ,y) - smooth ν r d o b 1 (σ,y)|) (base ν (box r)) :=
    ((smooth_at _ _ _ _ _ _ _).sub (smooth_at _ _ _ _ _ _ _)).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  unfold detail
  rw [← integral_add (hi s) (hi t)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hi s).add (hi t)) (ae_of_all _ fun y =>
      (abs_sub_le (smooth ν r d o b s (σ,y)) (smooth ν r d o b 1 (σ,y))
        (smooth ν r d o b t (σ,y))).trans_eq (congrArg (_ + ·) (abs_sub_comm _ _)))

theorem fluctuation_step (ν : State) (r d : ℕ) (o : Site) (b s t : ℕ) (σ : SpinConfiguration 2) :
    fluctuation ν r d o b s σ ≤ fluctuation ν r d o b t σ + detail ν r d o b s t σ := by
  have hi : Integrable (fun y => |smooth ν r d o b t (σ,y) - 1|) (base ν (box r)) :=
    ((smooth_at _ _ _ _ _ _ _).sub continuous_const).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable
      (fun y => |smooth ν r d o b s (σ,y) - smooth ν r d o b t (σ,y)|) (base ν (box r)) :=
    ((smooth_at _ _ _ _ _ _ _).sub (smooth_at _ _ _ _ _ _ _)).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [add_comm, fluctuation, fluctuation, detail, ← integral_add hj hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hj.add hi) (ae_of_all _ fun y =>
      abs_sub_le (smooth ν r d o b s (σ,y)) (smooth ν r d o b t (σ,y)) 1)

theorem first_fluctuation (hν : IsFreeBoundaryState betaChi ν) (r d : ℕ) (o : Site)
    (hb : 1 ≤ b) (σ : SpinConfiguration 2) :
    fluctuation ν r d o b 1 σ =
      variation.score betaChi ν (move o (box d)) (move o (box r)) σ := by
  rw [← variation.moving_score hν]
  simp only [fluctuation, first_smooth _ _ _ _ hb, table, Function.uncurry_apply_pair,
    add_zero, gap]

/-- No smoothing is carried out strictly below the initial spatial scale. -/
def chosen (b r s : ℕ) := if 2 * r ≤ b * s then s else 1

theorem telescope (hν : IsFreeBoundaryState betaChi ν) (r d : ℕ) (o : Site)
    (hb : 1 ≤ b) (m : ℕ) (σ : SpinConfiguration 2) :
    variation.score betaChi ν (move o (box d)) (move o (box r)) σ ≤
      fluctuation ν r d o b (chosen b r (2 ^ m)) σ +
        ∑ j ∈ Finset.range m,
          detail ν r d o b (chosen b r (2 ^ j)) (chosen b r (2 * 2 ^ j)) σ := by
  induction m with
  | zero => simp [chosen, first_fluctuation hν r d o hb]
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    refine ih.trans ?_
    have ht := fluctuation_step ν r d o b (chosen b r (2 ^ m))
      (chosen b r (2 * 2 ^ m)) σ
    rw [add_comm (∑ _ ∈ _, _), ← add_assoc]
    exact add_le_add_left ht _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
