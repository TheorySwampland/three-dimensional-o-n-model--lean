module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Sheet
import Mathlib.Algebra.Order.Star.Real

/-! Marked estimates for one low term of the noise. Both orientations are measured on
the original endpoint space. See positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale Old Level NewGain SumGain RowOn)

/-- Combining both assignments of the first-slot mark. -/
theorem rank_sum {V : Type} {Λ : Scale V} {J ℓ d : ℕ} (hR : RankPlan Λ J ℓ) (hd : d ≤ 6)
    {D E a b : ℝ} (hD : 0 < D) (hE : 0 < E) (ha : 0 ≤ a) (hb : 0 ≤ b) {f : Bool → ℝ}
    (h₁ : f false ≤ D * ((Λ.v^d)⁻¹ * √((rankBase Λ : ℝ)^d) * a))
    (h₂ : f true ≤ E * ((Λ.v^d)⁻¹ * √((rankBase Λ : ℝ)^d) * b)) :
    ∑ t, f t ≤ (D+E) * price Λ * (a+b) := by
  have hv := Λ.v_pos
  have h₃ : 0 ≤ (Λ.v^d)⁻¹ * √((rankBase Λ : ℝ)^d) := by positivity
  have h₄ := hR.price_le hd
  rw [Fintype.sum_bool,add_comm (f true),mul_add]
  refine (add_le_add h₁ h₂).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right hE.le) h₄ h₃
      (add_nonneg hD.le hE.le)) ha
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left hD.le) h₄ h₃
      (add_nonneg hD.le hE.le)) hb

/-- Same-side insertion of a degree-`d` tensor with a Hilbert–Schmidt bound. -/
theorem norm_pulse_add {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {K J ℓ : ℕ}, Λ.A = A → RankPlan Λ J ℓ →
      ∀ (site : Fin K → V) (m : ℕ) (I : Option (Set V))
      {U : Fin K → (Fin d → V) → ℝ} {G F : Fin K → Entry V → C → ℝ} {α α' η η' : ℝ},
      (∀ j, Adds (U j) (G j) (F j)) → (∀ j, Symmetric (G j)) →
      NewGain (fine K Λ) (rankBase Λ) ℓ 2 (sheet site m none U) α (2*((d:ℝ)+3)) →
      norm 2 (sheet site m I U) ≤ α' → 0 ≤ η →
      (∀ j : Fin K, Bands Λ ℓ (fun I => cellRows site m J Λ I j (G j)) η (((d:ℝ)+3)/2)) →
      Cover (fun j : Fin K => cellRows site m J Λ I j (G j)) η' →
      norm 4 (pulse site m J Λ I F) ≤ D * price Λ * (α * η' + α' * η) := by
  obtain ⟨D,hD,h⟩ := same_low hA d
  obtain ⟨E,hE,h'⟩ := Insert.same_rows hA d
  refine ⟨D+E,by positivity,fun {V C} _ _ _ _ {Λ K J ℓ} hΛ hR site m I {U G F α α' η η'}
    hF hG hX hY hη hB hC => ?_⟩
  have hr := (hR.fine K).toRanks hd
  have h₁ := h hΛ hr false hX (cover_older site m J Λ I hC) (older_level site m J Λ I hG)
  have h₂ := h' (Λ := fine K Λ) hΛ hr (choose d true) hY hη (older_level site m J Λ none hG)
    fun j => rowOn_of_bands site m Λ J j (hG j) (hB j)
  refine (pulse_two site m J Λ I hF).trans (rank_sum hR hd hD hE ?_ ?_ h₁ h₂)
  · exact mul_nonneg ((norm_nonneg _ _).trans hX.1) hC.nonneg
  · exact mul_nonneg ((norm_nonneg _ _).trans hY) hη

/-- Opposite-side insertion using the fourth sums over old and new windows. -/
theorem norm_reverse_add {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {K J ℓ : ℕ}, Λ.A = A → RankPlan Λ J ℓ →
      ∀ (site : Fin K → V) (m : ℕ) (I : Option (Set V))
      {U : Fin K → (Fin d → V) → ℝ} {G F : Fin K → Entry V → C → ℝ} {α α' η η' : ℝ},
      (∀ j, Adds (U j) (G j) (F j)) → (∀ j, Symmetric (G j)) →
      SumGain (fine K Λ) (rankBase Λ) ℓ (sheet site m none U) α (((d:ℝ)+3)/2) →
      norm 4 (sheet site m I U) ≤ α' → 0 ≤ η →
      (∀ j : Fin K, Bands Λ ℓ (fun I => cellRows site m J Λ I j (G j)) η ((d:ℝ)+3)) →
      Cover (fun j : Fin K => cellRows site m J Λ I j (G j)) η' →
      norm 4 (reverse site m J Λ I F) ≤ D * price Λ * (α * η' + α' * η) := by
  obtain ⟨D,hD,h⟩ := opposite_low hA d
  obtain ⟨E,hE,h'⟩ := Insert.other_rows hA d
  refine ⟨D+E,by positivity,fun {V C} _ _ _ _ {Λ K J ℓ} hΛ hR site m I {U G F α α' η η'}
    hF hG hX hY hη hB hC => ?_⟩
  have hr := (hR.fine K).toRanks hd
  have h₁ := h hΛ hr false hX (cover_older site m J Λ I hC) (older_level site m J Λ I hG)
  have h₂ := h' (Λ := fine K Λ) hΛ hr (choose d true) hY hη (older_level site m J Λ none hG)
    fun j => rowOn_of_bands site m Λ J j (hG j) (hB j)
  refine (reverse_two site m J Λ I hF).trans (rank_sum hR hd hD hE ?_ ?_ h₁ ?_)
  · exact mul_nonneg ((norm_nonneg _ _).trans hX.1) hC.nonneg
  · exact mul_nonneg ((norm_nonneg _ _).trans hY) hη
  · rw [opposite_eq]
    exact h₂

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
