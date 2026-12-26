module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Arithmetic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cover

/-! The strict live projection of a frozen table and the corners needed by the window
estimates. The strict boundary costs one application of the common bound for nested cuts.
See positive/insert.md (2), positive/dominance.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Matrix Finset Schatten Ladder

namespace Schatten

variable {n X : Type} [Fintype n] [DecidableEq n] {e : n → ℕ} {p : n → X}
  {c c' : n → ℝ} {K τ : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem live_frozen (e : n → ℕ) (c : n → ℝ) (p : n → X) (G : ℕ → X → X → ℝ) (k : ℕ) :
    lift e c p k (G k) = cut e (k+1) (cut e k (frozen e c p G k)) := by
  ext a b
  simp only [lift,cut,frozen,Matrix.of_apply]
  by_cases h : k < e a ∧ k < e b
  · have h₁ : k ≤ min (e a) (e b) := le_min h.1.le h.2.le
    rw [min_eq_left h₁,ite_eq_left h,ite_eq_left (show k+1 ≤ e a ∧ k+1 ≤ e b from h),
      ite_eq_left ⟨h.1.le,h.2.le⟩]
  · rw [ite_eq_right h,ite_eq_right (show ¬(k+1 ≤ e a ∧ k+1 ≤ e b) from h)]

/-- A common majorant for the strictly live rows. -/
theorem active_of_cut : ∃ C > 0, ∀ {n X : Type} [Fintype n] [DecidableEq n]
    (e : n → ℕ) (c : n → ℝ) (p : n → X) (G : ℕ → X → X → ℝ) (K τ : ℕ), (∀ a, e a ≤ K) →
    ∀ D : Matrix n n ℝ, D.PosSemidef →
    (∀ k : Fin K, k.val < τ → Below (cut e k (frozen e c p G k)) D) →
    ∃ B : Matrix n n ℝ, B.PosSemidef ∧ √(norm 4 B) ≤ C * √(norm 4 D) ∧
      ∀ k : Fin K, k.val < τ → Below (lift e c p k (G k)) B := by
  obtain ⟨C,hC,h⟩ := exists_cut
  refine ⟨√C,by positivity,fun {n X} _ _ e c p G K τ he D hd hD => ?_⟩
  obtain ⟨B,hB,h₁,h₂⟩ := h e K he D hd
  refine ⟨B,hB,by rw [← Real.sqrt_mul hC.le]; exact Real.sqrt_le_sqrt h₁,fun k hk => ?_⟩
  rw [live_frozen]
  exact (cut_mono (hD k hk) (k.val+1)).trans (h₂ _ k.isLt)

omit [Fintype n] [DecidableEq n] in
theorem lift_zero (e : n → ℕ) (c : n → ℝ) (p : n → X) (k : ℕ) : lift e c p k 0 = 0 := by
  ext a b; simp [lift]

/-- Two different marks are read from one positive kernel. -/
theorem cover_raise {F : Fin K → X → X → ℝ}
    (hF : ∀ j : Fin K, j.val < τ → Kernel (F j))
    {D D' : Matrix n n ℝ} (hd : D.PosSemidef) (hd' : D'.PosSemidef)
    (hD : ∀ j : Fin K, j.val < τ → Below (lift e c p j (F j)) D)
    (hD' : ∀ j : Fin K, j.val < τ → Below (lift e c' p j (F j)) D') :
    Lift.Cover (fun j : Fin K => raise e c c' p j (if j.val < τ then F j else 0))
      (√(norm 4 D) * √(norm 4 D')) := by
  let M (j : Fin K) := lift (Sum.elim e e) (Sum.elim c' c) (Sum.elim p p) j
    (if j.val < τ then F j else 0)
  refine ⟨M,D,D',⟨fun j => ?_,fun j => ?_,fun j => ?_⟩,rfl,?_⟩
  · refine lift_pos ?_ _
    split_ifs with hj
    · exact hF j hj
    · exact Kernel.zero
  · change Below (lift e c p j (if j.val < τ then F j else 0)) D
    split_ifs with hj
    · exact hD j hj
    · rw [lift_zero]; exact below_zero hd
  · change Below (lift e c' p j (if j.val < τ then F j else 0)) D'
    split_ifs with hj
    · exact hD' j hj
    · rw [lift_zero]; exact below_zero hd'
  · exact (Real.sqrt_mul (norm_nonneg _ _) _).le

end Schatten

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
