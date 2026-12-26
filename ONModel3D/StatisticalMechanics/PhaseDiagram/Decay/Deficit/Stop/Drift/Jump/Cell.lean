module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Cell

/-! The one-step eighth-norm insertion on the whole column side, with its own mark.
See onset/jump.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (oneRow)

theorem cell_eight {A : ℝ} (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {K J ℓ : ℕ}, Λ.A = A → RankPlan Λ J ℓ →
      ∀ (site : Fin K → V) (m : ℕ) (j : Fin K) (I : Option (Set V))
      {U : (Fin d → V) → ℝ} {G F : Entry V → C → ℝ} {α α' η η' : ℝ},
      Adds U G F → Symmetric G → LowGain site m Λ j ℓ I U α α' →
      BandsEight Λ ℓ (fun I => cellRows site m J Λ I j G) η (((d:ℝ)+3)/2) →
      norm 8 (cellRows site m J Λ I j G) ≤ η' →
      norm 8 (cellRows site m J Λ I j F) ≤ D * price Λ * (α * η' + α' * η) := by
  obtain ⟨D,hD,h⟩ := select_eight hA d hd
  refine ⟨D,hD,fun {V C} _ _ _ _ {Λ K J ℓ} hΛ hR site m j I {U G F α α' η η'} hF hG hU hB hI => ?_⟩
  have h₁ := eightOn_of_bands site m J j hG hB
  have h₂ := h hΛ hR false hU.1.1 ((rows_eight site m J j I G).trans hI)
    (rows_level site m Λ J I j hG) (.inl hU.1)
  have h₃ := h hΛ hR true hU.2 h₁.1 (rows_level site m Λ J none j hG) (.inr h₁)
  rw [cell_select site m J Λ I j hF,Fintype.sum_bool]
  simp only [← rows_old,tag, Bool.false_eq_true, Bool.not_true,Bool.not_false,ite_false,ite_true]
  refine (norm_mul_le_top (by norm_num) _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _ _)
    ((top_transpose _).trans_le (top_out site m J d))).trans ((norm_add_le (by norm_num) _ _).trans ?_)
  rw [add_comm (α * η'),mul_add]
  exact add_le_add h₃ h₂

variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {K J d ℓ : ℕ} [NeZero d]

omit [Fintype V] in
theorem marked_tagged (site : Fin K → V) (m : ℕ) (j : Fin K) {U : (Fin d → V) → ℝ}
    (h : ∀ z a, U (z ∘ Equiv.swap 0 a) = U z) :
    MarkedColumns fun I => oneRow (tagged site m j I U) := by
  constructor
  · intro o z a
    have h₁ : sites (z ∘ Equiv.swap 0 a) = sites z ∘ Equiv.swap 0 a := rfl
    simp only [Insert.oneRow,of_apply,tagged,kernel,marked_test,test,Option.elim_none,ite_true,
      liveWeight_perm,h₁,h]
  · intro I o z
    simp only [Insert.oneRow,of_apply,tagged,marked_test,test,Option.elim_none,Option.elim_some,ite_true]

variable {s w : ℝ} {R : ℕ} {Λ : Scale ↥(slab s w R)}

theorem bands_eight_of_marks {Y : Option (Set ↥(slab s w R)) → Matrix V C ℝ}
    (hY : MarkedRows Y) (hr : RankPlan Λ J ℓ) (hT : Λ.T = R)
    (hh : ∀ x, Λ.height x = (x.val 0).toNat) {θ η e : ℝ}
    (hθ : 0 ≤ θ) (he : e ≤ Λ.A/2 * θ)
    (h : ∀ I : Joint.Mark R, norm 8 (Y (I.label s w)) ≤ η * I.size^θ) :
    BandsEight Λ ℓ Y (2 * 4^θ * η) e := by
  refine hY.bands_eight hr hθ he ?_ (fun k hk c hc => ?_)
  · have h₁ : norm 8 (Y none) ≤ η * 1^θ := h none
    simpa only [Real.one_rpow,mul_one] using h₁
  · rw [hT] at hk
    rw [← Joint.Tag.region_atLevel hT hh hk hc]
    exact h (some (Joint.Tag.atLevel hk hc))

theorem lowGain_of_marks {site : Fin K → ↥(slab s w R)} {m : ℕ} {j : Fin K}
    {U : (Fin d → ↥(slab s w R)) → ℝ} (hU : ∀ z a, U (z ∘ Equiv.swap 0 a) = U z)
    (hr : RankPlan Λ J ℓ) (hT : Λ.T = R) (hh : ∀ x, Λ.height x = (x.val 0).toNat)
    (hd : d ≤ 6) {θ α : ℝ} (hθ : 0 ≤ θ) (he : 2*((d:ℝ)+3) ≤ Λ.A/2 * θ)
    (h : ∀ I : Joint.Mark R, norm 2 (oneRow (tagged site m j (I.label s w) U)) ≤ α * I.size^θ)
    (I : Joint.Mark R) {α' : ℝ} (h' : norm 2 (oneRow (tagged site m j (I.label s w) U)) ≤ α') :
    LowGain site m Λ j ℓ (I.label s w) U (2 * 4^θ * α) α' := by
  refine ⟨(marked_tagged site m j hU).newGain hr hd (by norm_num) hθ he ?_
    (fun k hk c hc => ?_),h'⟩
  · have h₁ : norm 2 (oneRow (tagged site m j none U)) ≤ α * 1^θ := h none
    simpa only [Real.one_rpow,mul_one] using h₁
  · rw [hT] at hk
    rw [← Joint.Tag.region_atLevel hT hh hk hc]
    exact h (some (Joint.Tag.atLevel hk hc))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
