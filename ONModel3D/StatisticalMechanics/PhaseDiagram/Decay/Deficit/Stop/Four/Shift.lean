module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Mass

/-! Live Hilbert–Schmidt costs of the scalar drift and of the fourth cumulant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Walk μ K}
  {S : Low.Stop T} {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ}
  {γ : Fin K → Record K → ℝ} {ξ : Record K}

omit [Fintype V] [DecidableEq V] in
theorem shifted_eq (k : Fin K) (x : Fin d → V) :
    shifted S Q v d ξ k x = Low.upTo (S.time ξ) k (Low.driftAt T Q v k ξ x) := by
  rw [shifted,Walk.atom_responses]
  rfl

theorem first_le :
    norm 2 (Low.keep (fun _ x => Lift.test I x)
        (Matrix.of (Low.maskOne site m (S.first Q v ξ)))) ≤
      4 * norm 2 (Lift.sheet site m I (shifted S Q v 1 ξ)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _ _)) ?_
  rw [norm_two_sq]
  refine active_sq (by decide) (Lift.unary V).symm _ _ fun k x => ?_
  simp only [Low.keep,of_apply,Low.maskOne,Low.Stop.first,shifted_eq]
  split_ifs with hx ht
  · intro _
    exact ⟨hx,fun a => by fin_cases a; exact ht,rfl⟩
  all_goals intro h; exact (h rfl).elim

theorem second_le :
    norm 2 (Low.keep (fun _ (x : V × V) => Lift.test I x.1)
      (Matrix.of fun k x => Low.maskTwo site m (S.second Q v ξ) k x.1 x.2)) ≤
      4 * norm 2 (Lift.sheet site m I (shifted S Q v 2 ξ)) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _ _)) ?_
  rw [norm_two_sq]
  refine active_sq (by decide) (Lift.binary V).symm _ _ fun k x => ?_
  simp only [Low.keep,of_apply,Low.maskTwo,Low.Stop.second,shifted_eq]
  split_ifs with hx ht
  · intro _
    exact ⟨hx,fun a => by fin_cases a; exact ht.1; exact ht.2,rfl⟩
  all_goals intro h; exact (h rfl).elim

theorem triple_le {M : Matrix (Fin K × V) (V × V) ℝ} {U : Fin K → (Fin 3 → V) → ℝ}
    (h : ∀ k x y z, M (k,x) (y,z) ≠ 0 → Lift.test I x ∧ count site x (k.val+1) < m ∧
      count site y (k.val+1) < m ∧ count site z (k.val+1) < m ∧ M (k,x) (y,z) = U k ![x,y,z]) :
    norm 2 M ≤ 4 * norm 2 (Lift.sheet site m I U) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg _ _)) ?_
  let X := fun (k : Fin K) (c : V × V × V) => M (k,c.1) c.2
  rw [norm_two_sq,Fintype.sum_prod_type]
  refine le_trans ?_ (active_sq (by decide) (ternary V).symm U X ?_)
  · simp only [X,Fintype.sum_prod_type,le_refl]
  · rintro k ⟨x,y,z⟩ hn
    obtain ⟨hx,h1,h2,h3,he⟩ := h k x y z hn
    exact ⟨hx,fun a => by fin_cases a; exact h1; exact h2; exact h3,he⟩

theorem third_le :
    norm 2 (Low.keep (fun y x => Lift.test I y.2 ∧ count site y.2 (y.1.val+1) < m ∧
      count site x.1 (y.1.val+1) < m ∧ count site x.2 (y.1.val+1) < m) (S.thirdRows Q v ξ)) ≤
      4 * norm 2 (Lift.sheet site m I (shifted S Q v 3 ξ)) := by
  refine triple_le fun k x y z => ?_
  simp only [Low.keep,of_apply,Low.Stop.thirdRows,shifted_eq]
  split_ifs with h
  · exact fun _ => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,rfl⟩
  · exact fun hn => (hn rfl).elim

/-- The third response to the raw signal. -/
def thermal (S : Low.Stop T) (Q : V → Ω → ℝ) (site : Fin K → V)
    (γ : Fin K → Record K → ℝ) (ξ : Record K) (k : Fin K) (x : Fin 3 → V) : ℝ :=
  Low.upTo (S.time ξ) k (γ k ξ) * Low.cumulantAt T Q k.val ξ (Fin.cons (site k) x)

theorem four_le {t : V → ℕ} (ht : ∀ k : Fin K, ∀ x, k.val < t x → count site x (k.val+1) < m) :
    norm 2 (Low.keep (fun p _ => Lift.test I p.2) (S.fourRows Q site γ ξ t)) ≤
      4 * norm 2 (Lift.sheet site m I (thermal S Q site γ ξ)) := by
  refine triple_le fun k x y z => ?_
  simp only [Low.keep,of_apply,Low.Stop.fourRows,lt_min_iff]
  split_ifs with h h'
  · exact fun _ => ⟨h,ht _ _ h'.1,ht _ _ h'.2.1,ht _ _ h'.2.2,rfl⟩
  all_goals exact fun hn => (hn rfl).elim

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
