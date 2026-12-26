module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Arithmetic

/-! Products of the mark costs. Strong estimates on two different factors use Hölder
only for the estimate with two strong marks. See positive/insert.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {R : ℕ} {I I' : Mark R}
  {p δ B C D c : ℝ} {X Y : Ω → ℝ}

theorem moment_product (T : Schatten.Tree Ω) (hp : 0 < p) (X Y : Ω → ℝ) :
    T.moment (p/2) (fun ω => X ω * Y ω) ≤ T.moment p X * T.moment p Y := by
  have hp₂ : 0 < p/2 := by positivity
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hx := T.moment_nonneg p X
  have hy := T.moment_nonneg p Y
  rw [T.moment_le_iff hp₂ (mul_nonneg hx hy),Real.mul_rpow hx hy]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h₁ := T.mean_mul_le h₂ (fun ω => |X ω|^(p/2)) (fun ω => |Y ω|^(p/2))
  rwa [T.moment_pow (by norm_num) hp₂,T.moment_pow (by norm_num) hp₂,div_mul_cancel₀ _ two_ne_zero] at h₁

theorem moment_bounded_product (T : Schatten.Tree Ω) (hp : 0 < p) (X Y : Ω → ℝ)
    (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ ω, 0 ≤ Y ω) (hY : ∀ ω, Y ω ≤ c) (hc : 0 ≤ c) :
    T.moment p (fun ω => X ω * Y ω) ≤ T.moment p X * c := by
  have h₁ := moment_le (T := T) hp.le (Y := fun ω => c * X ω) (fun ω => mul_nonneg (hx ω) (hy ω))
    fun ω => (mul_le_mul_of_nonneg_left (hY ω) (hx ω)).trans_eq (mul_comm _ _)
  rwa [T.moment_smul hp,abs_of_nonneg hc,mul_comm c] at h₁

theorem One.mul (h : One T p δ B C I X) (hp : 0 < p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h' : One T p δ B D I' Y) : Two T p δ B (C*D) I I' (fun ω => X ω * Y ω) := by
  have hi := I.size_pos
  have hj := I'.size_pos
  have h₁ := T.moment_nonneg p X
  have h₂ := T.moment_nonneg p Y
  refine ⟨fun ω => mul_nonneg (h.nonneg ω) (h'.nonneg ω),fun ω => ?_,?_,?_,?_⟩
  · exact (mul_le_mul (h.weak ω) (h'.weak ω) (h'.nonneg ω) ((h.nonneg ω).trans (h.weak ω))).trans_eq
      (by ring)
  · refine (moment_bounded_product T hp X Y h.nonneg h'.nonneg h'.weak (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right h.strong (by positivity)).trans_eq (by ring)
  · have h₃ := moment_bounded_product T hp Y X h'.nonneg h.nonneg h.weak (by positivity)
    simp only [mul_comm (Y _)] at h₃
    exact h₃.trans ((mul_le_mul_of_nonneg_right h'.strong (by positivity)).trans_eq (by ring))
  · exact (moment_product T hp X Y).trans
      ((mul_le_mul h.strong h'.strong h₂ (h₁.trans h.strong)).trans_eq (by ring))

theorem One.sum {ι : Type} [Fintype ι] {f : ι → Ω → ℝ} {a : ι → ℝ}
    (hp : 1 ≤ p) (h : ∀ i, One T p δ B (a i) I (f i)) :
    One T p δ B (∑ i, a i) I (fun ω => ∑ i, f i ω) := by
  refine ⟨fun ω => sum_nonneg fun i _ => (h i).nonneg ω,
    fun ω => (sum_le_sum fun i _ => (h i).weak ω).trans_eq ?_,
    (T.moment_sum_le hp univ f).trans ((sum_le_sum fun i _ => (h i).strong).trans_eq ?_)⟩
  · rw [sum_mul]
  · rw [sum_mul,sum_mul]

theorem Two.sum {ι : Type} [Fintype ι] {f : ι → Ω → ℝ} {a : ι → ℝ}
    (hp : 2 ≤ p) (h : ∀ i, Two T p δ B (a i) I I' (f i)) :
    Two T p δ B (∑ i, a i) I I' (fun ω => ∑ i, f i ω) := by
  have h₁ := T.moment_sum_le (show 1 ≤ p by linarith) univ f
  have h₂ := T.moment_sum_le (show 1 ≤ p/2 by linarith) univ f
  refine ⟨fun ω => sum_nonneg fun i _ => (h i).nonneg ω,
    fun ω => (sum_le_sum fun i _ => (h i).weak ω).trans_eq ?_,
    h₁.trans ((sum_le_sum fun i _ => (h i).left).trans_eq ?_),
    h₁.trans ((sum_le_sum fun i _ => (h i).right).trans_eq ?_),
    h₂.trans ((sum_le_sum fun i _ => (h i).both).trans_eq ?_)⟩ <;>
    simp only [← sum_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
