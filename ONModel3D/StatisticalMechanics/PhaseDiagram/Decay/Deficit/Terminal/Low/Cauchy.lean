module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Jensen
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Clip

/-! The square norm of a test-weighted posterior mean is bounded by the operator
norm of the unweighted Gram matrix. The weight may depend on later reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace Table.Partition

variable {Ω V I : Type} [MeasurableSpace Ω] {K l : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K}
  {G : Record K → Ω → ℝ}

theorem passing_sum (hq : Regular q μ) (hG : Weight G) {F : I → Ω → ℝ}
    (s : Finset I) (hF : ∀ i, Tame (F i)) :
    passing P q μ l ξ G (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, passing P q μ l ξ G (F i) := by
  unfold passing
  simp only [mul_sum]
  exact P.cond_sum hq s (fun i _ η => ((hG.tame_test η).mul (hF i)).integrable)

omit [IsProbabilityMeasure μ] in
theorem passing_smul (c : ℝ) (F : Ω → ℝ) :
    passing P q μ l ξ G (fun ω => c * F ω) = c * passing P q μ l ξ G F := by
  unfold passing
  simp_rw [mul_left_comm _ c]
  exact P.cond_smul c

variable [Fintype I] {Z : I → Ω → ℝ}

theorem after_square (hq : Regular q μ) (hZ : ∀ i, Tame (Z i)) (y : I → ℝ) :
    after P q μ l ξ (fun ω => (∑ i, y i * Z i ω) ^ 2) =
      ∑ i, ∑ j, gram (after P q μ l ξ) Z i j * y i * y j := by
  let W (i j : I) (ω : Ω) := y j * (y i * (Z i ω * Z j ω))
  have hw (i j) : Tame (W i j) := (Screen.tame_const _).mul
    ((Screen.tame_const _).mul ((hZ i).mul (hZ j)))
  have he : (fun ω => (∑ i, y i * Z i ω) ^ 2) = fun ω => ∑ i, ∑ j, W i j ω := by
    funext ω
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold W; ring
  rw [he,after,P.cond_sum hq univ
    (Φ := fun i _ ω => ∑ j, W i j ω)
    (fun i _ _ => (Screen.tame_sum univ fun j _ => hw i j).integrable)]
  refine sum_congr rfl fun i _ => ?_
  rw [P.cond_sum hq univ (Φ := fun j _ => W i j) (fun j _ _ => (hw i j).integrable)]
  refine sum_congr rfl fun j _ => ?_
  unfold W
  rw [P.cond_smul,P.cond_smul,gram,Matrix.of_apply,after]
  ring

theorem passing_size (hq : Regular q μ) (hG : Weight G) (hZ : ∀ i, Tame (Z i))
    {c : ℝ} (h : Bound (gram (after P q μ l ξ) Z) c) :
    size (fun i => passing P q μ l ξ G (Z i)) ^ 2 ≤ c := by
  let y := fun i => passing P q μ l ξ G (Z i)
  let Y := fun ω => ∑ i, y i * Z i ω
  have ht (i) : Tame (fun ω => y i * Z i ω) := (Screen.tame_const _).mul (hZ i)
  have he : passing P q μ l ξ G Y = size y ^ 2 := by
    unfold Y
    rw [passing_sum hq hG univ ht,size_sq]
    exact sum_congr rfl fun i _ => (passing_smul (y i) (Z i)).trans (sq _).symm
  have h₁ := passing_sq (P := P) (ξ := ξ) (l := l) hq hG
    (Screen.tame_sum univ fun i _ => ht i)
  rw [he,after_square hq hZ y] at h₁
  have h₂ := h₁.trans ((le_abs_self _).trans (h.2 y y))
  rw [sq (size y ^ 2),mul_assoc,← sq (size y)] at h₂
  rcases (sq_nonneg (size y)).eq_or_lt with h₀ | h₀
  · exact h₀.symm.trans_le h.1
  · exact le_of_mul_le_mul_right h₂ h₀

theorem passing_gram [DecidableEq I] (hq : Regular q μ) (hG : Weight G)
    (hZ : ∀ i, Tame (Z i)) :
    size (fun i => passing P q μ l ξ G (Z i)) ^ 2 ≤
      Schatten.norm 4 (gram (after P q μ l ξ) Z) := by
  exact passing_size hq hG hZ (bound_iff_top.mpr ⟨Schatten.norm_nonneg _ _,
    Schatten.top_le_norm (by norm_num) _⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
