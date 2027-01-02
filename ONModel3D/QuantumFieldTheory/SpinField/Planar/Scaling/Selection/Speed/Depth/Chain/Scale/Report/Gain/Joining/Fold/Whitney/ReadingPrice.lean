module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inverse graph weights have one fixed exponential price, so the unweighted reading may be tested at a larger precision chosen before the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1400000

open Filter Asymptotics Meet Meet.Weight Finset Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {w A : ℕ → ℝ} {N : ℕ → ℕ} {d : ℕ → X}
    {F : Flow.Frame κ} {p : ℕ → ℕ → F.Tone → X → Direction}
    {u : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone}
    {R : ℕ → F.Tone → ℝ} {G : Arm.Rate} {C H β : ℝ}

open Real (exp log)
open Magnetic.Word.Layer (load chart)

theorem absorb (hw : PositiveScale l w) (K : ℝ) (B M : ℕ) :
    ∃ N : ℕ, ∀ᶠ s in l, ∀ L : ℝ, L ≤ K*(B*Meet.window w s) →
      exp L * w s^N ≤ w s^M := by
  let b := ⌈K*B⌉₊
  have hb : ∀ᶠ s in l, K*(B*Meet.window w s) ≤ b*Meet.window w s := by
    filter_upwards [hw.large] with s hs
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hs)
  refine ⟨b+M+1,?_⟩
  filter_upwards [hw.growth b hb,hw.pos,
    hw.zero.eventually_le_const (inv_pos.mpr (Real.exp_pos (b:ℝ)))] with s hg hp hs L hl
  rw [pow_succ,pow_add,← mul_assoc,← mul_assoc,mul_right_comm]
  refine mul_le_of_le_one_left (pow_nonneg hp.le _) ?_
  refine (mul_le_mul ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl)
    (pow_nonneg hp.le b)).trans hg) hs hp.le (Real.exp_pos _).le).trans_eq ?_
  exact mul_inv_cancel₀ (Real.exp_pos _).ne'

theorem weight_price (hw : PositiveScale l w) (hF : 1 ≤ F.cost)
    (hβ : 0 ≤ β) (B M : ℕ) :
    ∃ N : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ B*Meet.window w s →
      (load F β t)⁻¹ * w s^N ≤ w s^M := by
  obtain ⟨N,hN⟩ := absorb hw |log (Flow.markPrice F.ratio.val)| B M
  refine ⟨N,?_⟩
  filter_upwards [hN,hw.pos] with s hs hw t ht
  exact (mul_le_mul_of_nonneg_right (Layer.inverse_bound hF hβ t)
    (pow_nonneg hw.le N)).trans (hs _ (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))

theorem read_terms (hw : PositiveScale l w) (hC : 1 ≤ C)
    (hv : Layer.Matches l (chart F) A N (Layer.weigh F β (Arm.layers p)) u C)
    (hg : ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), Arm.Graded (p s j t))
    {τ : ℕ → ℕ} (ht : Tendsto τ l l)
    (hr : Room l w (A ∘ τ) (N ∘ τ)) (B : ℕ) :
    ∀ᶠ D in atTop, ∀ m : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ B*Meet.window w s → ∀ x : X,
      (chart F).read t ((u (τ s) (depth w D s)).partialSum (m+1) x) =
        (load F β t)⁻¹ * ∑ k ∈ range (m+1),
          PowerSeries.coeff k (p (τ s) (depth w D s) t x) := by
  filter_upwards [Meet.Weight.valid hC hw B] with D hd m
  have hm := (eventually_all_finset (range (m+1))).mpr fun k _ => ht.eventually (hv k)
  filter_upwards [hm,ht.eventually hg,hr.graphs B,hr.interior D,hd] with s hu h₀ h₁ h₂ h₃ t he x
  have hf : F.size t ≤ A (τ s) := he.trans h₁
  have hj := mem_Icc.mpr ⟨h₃ _ he,h₂⟩
  rw [FormalMultilinearSeries.partialSum,map_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hh := congrArg (fun L : Meet.Weight.Coeff X ℝ k => L (fun _ => x))
    (hu k hk t hf _ hj)
  refine hh.trans ?_
  change (load F β t)⁻¹ *
    Arm.represent (p (τ s) (depth w D s) t) k (fun _ => x) = _
  rw [(h₀ _ hf _ hj).diagonal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
