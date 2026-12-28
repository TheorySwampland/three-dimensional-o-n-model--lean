module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic.Positivity

/-! Signed power substitutions in real coordinates. The orthant
is chosen on a subsequence and includes its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

def sign (e : ι → Bool) (i : ι) : ℝ := if e i then 1 else -1

def ramify (m : ℕ) (e : ι → Bool) (x : ι → ℝ) (i : ι) : ℝ := sign e i * x i ^ (m*2)

omit [Fintype ι] in
theorem sign_ne (e : ι → Bool) (i : ι) : sign e i ≠ 0 := by
  unfold sign
  split <;> simp

theorem ramify_prepared (m : ℕ) (e : ι → Bool) (i : ι) :
    Prepared (fun x => ramify m e x i) :=
  (Prepared.unit analyticAt_const (sign_ne e i)).mul ((Prepared.coord i).pow _)

theorem ramify_mono (m : ℕ) (e : ι → Bool) (a : ι →₀ ℕ) (x : ι → ℝ) :
    mono a (ramify m e x) = (mono a x ^ m)^2 * mono a (sign e) := by
  rw [mono,mono,mono,← pow_mul,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ramify,mul_pow,← pow_mul,Nat.mul_comm (m*2),pow_mul,mul_comm]

theorem ramify_pull {x : ℕ → ι → ℝ} (hx : Tendsto x atTop (𝓝 0))
    {m : ℕ} (hm : m ≠ 0) :
    ∃ e y σ, Pull x y (ramify m e) σ := by
  classical
  have h : ∃ᶠ n in atTop, ∃ e : ι → Bool, ∀ i, sign e i * |x n i| = x n i := by
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ⟨fun i => decide (0 ≤ x n i),fun i => ?_⟩
    by_cases hi : 0 ≤ x n i
    · simp [sign,hi,abs_of_nonneg hi]
    simp [sign,hi,abs_of_neg (lt_of_not_ge hi)]
  obtain ⟨e,he⟩ := frequently_exists.mp h
  obtain ⟨σ,hσ,hs⟩ := exists_seq_forall_of_frequently he
  let y (n : ℕ) (i : ι) := |x (σ n) i| ^ (((m*2:ℕ):ℝ)⁻¹)
  have h₂ : m*2 ≠ 0 := mul_ne_zero hm (by decide)
  refine ⟨e,y,σ,hσ,tendsto_pi_nhds.mpr ?_,?_,?_,?_⟩
  · intro i
    have ht : Tendsto (fun n => |x (σ n) i|) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Pi.zero_apply,abs_zero] using
        (tendsto_pi_nhds.mp (hx.comp hσ) i).abs
    exact ht.rpow_const_nhds_zero (by positivity)
  · apply AnalyticAt.pi
    intro i
    exact analyticAt_const.mul ((coord i).pow _)
  · funext i
    simp [ramify,zero_pow,h₂]
  refine Eventually.of_forall fun n => funext fun i => ?_
  simp only [ramify,y,Real.rpow_inv_natCast_pow (abs_nonneg _) h₂]
  exact hs n i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
