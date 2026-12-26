module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Factor
import Mathlib.Tactic.Linarith

/-! When the observation matrix carries the other strong mark, take a maximum over
an additional weak mark before integrating. The price of this maximum uses the spare
power of its width. See positive/insert.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {R : ℕ} {I I' : Mark R}
  {p δ B C : ℝ} {X : Mark R → Ω → ℝ}

/-- The cost with the additional weak mark removed. -/
def envelope (δ : ℝ) (X : Mark R → Ω → ℝ) (ω : Ω) : ℝ :=
  univ.sup' univ_nonempty fun i => X i ω / i.size^(δ/4)

omit [Fintype Ω] in
theorem le_envelope (δ : ℝ) (X : Mark R → Ω → ℝ) (i : Mark R) (ω : Ω) :
    X i ω ≤ envelope δ X ω * i.size^(δ/4) := by
  have hi := i.size_pos
  exact (div_le_iff₀ (by positivity)).mp (le_sup' (fun j => X j ω / j.size^(δ/4)) (mem_univ i))

omit [Fintype Ω] in
theorem envelope_nonneg (δ : ℝ) (h : ∀ i ω, 0 ≤ X i ω) (ω : Ω) : 0 ≤ envelope δ X ω := by
  have h₁ := (h none ω).trans (le_envelope δ X none ω)
  simpa [Mark.size] using h₁

omit [Fintype Ω] in
theorem envelope_le (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ∀ i ω, X i ω ≤ C * i.size^(δ/2)) (ω : Ω) : envelope δ X ω ≤ C := by
  refine sup'_le _ _ fun i _ => ?_
  have hi := i.size_pos
  rw [div_le_iff₀ (by positivity)]
  exact (h i ω).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hi i.size_le (by linarith)) hC)

theorem envelope_moment (hp : 1 ≤ p) (hδ : 8 ≤ p*δ) (hC : 0 ≤ C)
    (h : ∀ i, T.moment p (X i) ≤ C * i.size^(δ/2)) : T.moment p (envelope δ X) ≤ 3 * C := by
  let Y (i : Mark R) (ω : Ω) := X i ω / i.size^(δ/4)
  have hp₀ : 0 < p := by linarith
  have h₁ (i : Mark R) : T.moment p (Y i) ≤ C * i.size^(δ/4) := by
    have hi := i.size_pos
    have he : Y i = fun ω => (i.size^(δ/4))⁻¹ * X i ω := funext fun _ => div_eq_inv_mul _ _
    rw [he,T.moment_smul hp₀,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    refine (h i).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_add hi,show δ/4+δ/4 = δ/2 by ring]
  have h₂ (ω : Ω) : |envelope δ X ω| ^ p ≤ ∑ i, |Y i ω| ^ p := by
    obtain ⟨i,hi,h₃⟩ := exists_mem_eq_sup' univ_nonempty (fun i => Y i ω)
    change |univ.sup' _ (fun i => Y i ω)| ^ p ≤ _
    rw [h₃]
    exact single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (Y j ω)) p) hi
  rw [T.moment_le_iff hp₀ (by positivity)]
  refine (Schatten.Tree.mean_mono h₂).trans ?_
  rw [T.mean_sum univ (fun i ω => |Y i ω| ^ p)]
  have h₃ (i : Mark R) : T.mean (fun ω => |Y i ω| ^ p) ≤ C^p * i.size^(δ/4*p) := by
    have hi := i.size_pos
    rw [Real.rpow_mul hi.le,← Real.mul_rpow hC (by positivity)]
    exact (T.moment_le_iff hp₀ (by positivity)).mp (h₁ i)
  refine (sum_le_sum fun i _ => h₃ i).trans ?_
  rw [← mul_sum,Real.mul_rpow (by norm_num) hC,mul_comm ((3:ℝ)^p)]
  refine mul_le_mul_of_nonneg_left ((Mark.sum_size R (by linarith : 2 ≤ δ/4*p)).trans ?_)
    (by positivity)
  exact Real.self_le_rpow_of_one_le (by norm_num) hp

theorem two_envelope (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hpδ : 8 ≤ p*δ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h : ∀ i, Two T p δ B C i I' (X i)) :
    One T p δ B (3*C) I' (envelope δ X) := by
  have hi := I'.size_pos
  refine ⟨envelope_nonneg _ (fun i => (h i).nonneg),fun ω => ?_,?_⟩
  · have h₁ (i : Mark R) (ω : Ω) : X i ω ≤ C * I'.size^(δ/2) * i.size^(δ/2) :=
      (h i).weak ω |>.trans_eq (by ring)
    exact (envelope_le hδ (by positivity) h₁ ω).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h₁ (i : Mark R) : T.moment p (X i) ≤ C * B * I'.size^δ * i.size^(δ/2) :=
      (h i).right.trans_eq (by ring)
    exact (envelope_moment hp hpδ (by positivity) h₁).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
