module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Level
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Readout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Sum

/-! The frozen matrix before the first report, positive/controller.md (1), from the estimates of the
low orders and of the orders from `L` on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset MeasureTheory Endpoint

section Marked

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

open scoped Classical in
/-- The weight of a cell with a label. -/
def labelWeight (site : Fin K → V) (m : ℕ) (A : ℝ) (L T : ℕ) (H : V → ℕ) (v : ℝ) (I : Option (Set V))
    (a : Cell J K V) : ℝ := if Marked I a.2.1 then coef site m A L T H v a else 0

omit [Fintype V] in
/-- The matrix with a label as a frozen matrix whose weights carry the label. -/
theorem marked_frozen {A : ℝ} {L T : ℕ} (H : V → ℕ) (v : ℝ) (I : Option (Set V))
    (G : ℕ → Ladder.Walk.Entry V → Ladder.Walk.Entry V → ℝ) :
    markedMatrix I I (pairMatrix (J := J) site m A L T H v fun k r x r' y => G k ⟨r,x⟩ ⟨r',y⟩) =
      Schatten.frozen Report.final (labelWeight site m A L T H v I) Report.table G K := by
  ext a b
  have h₁ : min K (min (Report.final a) (Report.final b)) = min a.2.2.val b.2.2.val :=
    min_eq_right ((min_le_left _ _).trans (Nat.lt_succ_iff.mp a.2.2.isLt))
  simp only [markedMatrix,pairMatrix,Schatten.frozen,labelWeight,Matrix.of_apply,h₁]
  by_cases ha : Marked I a.2.1 <;> by_cases hb : Marked I b.2.1 <;> simp [ha,hb,Report.table]
  ring

theorem marked_pos {A : ℝ} {L T : ℕ} (H : V → ℕ) (v : ℝ) (I : Option (Set V))
    {D : Ladder.Walk.Entry V → Ladder.Walk.Entry V → ℝ} (hD : Schatten.Kernel D) :
    (markedMatrix I I (pairMatrix (J := J) site m A L T H v fun _ r x r' y =>
      D ⟨r,x⟩ ⟨r',y⟩)).PosSemidef := by
  rw [marked_frozen H v I fun _ => D]
  have h₁ := Schatten.frozen_cut_pos (e := Report.final (J := J) (K := K) (V := V))
    (c := labelWeight site m A L T H v I) (p := Report.table) (G := fun _ => D) (fun _ => hD) 0
  rw [Schatten.cut_eq_self fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩] at h₁
  exact h₁

end Marked

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem kernel_start (hN : 2 ≤ N.val) (hij : i ≠ j) (R : ℕ) (S : Finset Site)
    {g₀ g : SpinConfiguration N → ℝ} (hg₀ : Integrable g₀ ν.toMeasure) (h0 : ∀ σ, 0 ≤ g₀ σ)
    (hz : 0 ≤ ∫ σ, g σ ∂ν.toMeasure) :
    Schatten.Kernel fun x y : Ladder.Walk.Entry ↥S => startTable i j ν R S g₀ g x.1 x.2 y.1 y.2 :=
  Schatten.kernel_mean hg₀ h0 hz fun x : Ladder.Walk.Entry ↥S =>
    Ladder.Walk.tame_third (tame_scaled hN hij R S) _ x.2

/-- The empty table before the first report. -/
theorem start_empty {R : ℕ} {S : Finset Site} {g₀ g : SpinConfiguration N → ℝ}
    (hg : Integrable g₀ ν.toMeasure) (h1 : ∀ σ, 0 ≤ g₀ σ ∧ g₀ σ ≤ 1)
    (hz : 1/2 ≤ ∫ σ, g σ ∂ν.toMeasure) (I : Option (Set ↥S)) [Fintype {x : Fin 0 → ↥S // Marked I x}] :
    Schatten.norm 4 (Matrix.of fun x y : {x : Fin 0 → ↥S // Marked I x} =>
      startTable i j ν R S g₀ g 0 x.val 0 y.val) ^ (1/2 : ℝ) ≤ I.elim 2 fun _ => 0 := by
  classical
  rcases I with _ | I
  · have h₁ (x y : {x : Fin 0 → ↥S // Marked none x}) :
        |startTable i j ν R S g₀ g 0 x.val 0 y.val| ≤ 2 := by
      have h₂ (E : (SpinConfiguration N → ℝ) → ℝ) (x : Fin 0 → ↥S) (σ : SpinConfiguration N) :
          Tensor.third E (scaled i j ν R S) x σ = 1 := by
        rw [Tensor.third,Tensor.corrected,Fintype.sum_subsingleton _ ∅,prod_empty,one_mul]
        have h₃ : (∅ : Finset (Fin 0))ᶜ = ∅ := by decide
        rw [h₃,Table.Partition.removal_eq]
        exact Table.Partition.expo_empty _
      have hz' : 0 < ∫ σ, g σ ∂ν.toMeasure := by linarith
      have h₃ : ∫ σ, g₀ σ ∂ν.toMeasure ≤ 1 := by
        have h₄ := integral_mono hg (integrable_const 1) fun σ => (h1 σ).2
        simpa using h₄
      have h₅ : 0 ≤ ∫ σ, g₀ σ ∂ν.toMeasure := integral_nonneg fun σ => (h1 σ).1
      simp only [startTable,h₂,mul_one]
      rw [abs_of_nonneg (div_nonneg h₅ hz'.le),div_le_iff₀ hz']
      linarith
    have h₂ : Fintype.card {x : Fin 0 → ↥S // Marked none x} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have h₃ : Schatten.norm 4 (Matrix.of fun x y : {x : Fin 0 → ↥S // Marked none x} =>
        startTable i j ν R S g₀ g 0 x.val 0 y.val) ≤ 2 := by
      refine (Schatten.norm_four_le_two _).trans ?_
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Schatten.norm_two_sq]
      have h₄ (x y : {x : Fin 0 → ↥S // Marked none x}) : (Matrix.of fun x y :
          {x : Fin 0 → ↥S // Marked none x} => startTable i j ν R S g₀ g 0 x.val 0 y.val) x y ^ 2 ≤ 4 := by
        rw [Matrix.of_apply,← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (h₁ x y) 2
        linarith
      refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h₄ x y).trans ?_
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have h₅ : (Fintype.card {x : Fin 0 → ↥S // Marked none x} : ℝ) ≤ 1 := by exact_mod_cast h₂
      have h₆ : (0:ℝ) ≤ Fintype.card {x : Fin 0 → ↥S // Marked none x} := Nat.cast_nonneg _
      nlinarith
    have h₄ := Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h₃ (by norm_num : (0:ℝ) ≤ 1/2)
    refine h₄.trans ?_
    change (2:ℝ) ^ (1/2 : ℝ) ≤ 2
    calc (2:ℝ) ^ (1/2 : ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  · have h₁ : IsEmpty {x : Fin 0 → ↥S // Marked (some I) x} := ⟨fun x => by
      obtain ⟨h,-⟩ := x.property
      exact absurd h (lt_irrefl 0)⟩
    have h₂ : (Matrix.of fun x y : {x : Fin 0 → ↥S // Marked (some I) x} =>
        startTable i j ν R S g₀ g 0 x.val 0 y.val) = 0 := by
      ext x
      exact h₁.elim x
    rw [h₂,Schatten.norm_zero (by norm_num),Real.zero_rpow (by norm_num)]
    exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
