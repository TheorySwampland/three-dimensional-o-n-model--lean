module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Balance

/-! At the first entrance of a large window its radii are all one.
The conditional bound for that window can be multiplied by the
square of its rank and summed over the newly entered windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def Entry (R : Rotor V E) (B S : V → Finset V) (C δ : ℝ) : Prop :=
  ∀ z, ∀ x ∈ S z, Row.Edge R (S z) x → ∀ q, Row.Fresh (S z) q → ∀ n,
    Row.touch R (B z) n x q ≤ C * Row.mass R (S z) x q + δ * R.M x q

def Intact (P : Finset V) (q : V → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ ∀ i ∉ P, q i = 1

def Adjacent (R : Rotor V E) (P : Finset V) (x : V) : Prop :=
  x ∈ P ∨ ∃ u ∈ P, R.base.jump u x ≠ 0

def finalValue (B S : V → Finset V) (C δ : ℝ) : Reward V :=
  fun T y => balance B S C δ T T y

variable {R : Rotor V E} {P : Finset V} {x : V} {q : V → ℝ}
  {B S : V → Finset V} {C δ : ℝ}

omit [Fintype V] in
theorem Intact.update (hq : Intact P q) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ q x) :
    Intact (insert x P) (Function.update q x r) := by
  refine ⟨update_nonneg hq.1 x hr,(update_le q x hr').trans hq.2.1,fun i hi => ?_⟩
  rw [Finset.mem_insert,not_or] at hi
  rw [Function.update_of_ne hi.1]
  exact hq.2.2 i hi.2

theorem entry_le (he : Entry R B S C δ) (hb : ∀ z, B z ⊆ S z)
    (hx : Adjacent R P x) (hq : Intact P q) (n : ℕ) (z : V)
    (hz : z ∈ reached S (insert x P) \ reached S P) :
    value R n P x (seen B z - fee S C δ z) q ≤ 0 := by
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hz
  have hu := (reached_insert.mp hi).resolve_right ho
  have hs (u : V) (hu' : u ∈ P) : u ∉ S z :=
    fun h => ho (mem_reached.mpr ⟨u,hu',h⟩)
  have ha : Row.Edge R (S z) x := by
    rcases hx with h|⟨u,hu',hu''⟩
    · exact (hs x h hu).elim
    · exact ⟨u,hs u hu',hu''⟩
  have hf : Row.Fresh (S z) q :=
    ⟨hq.1,hq.2.1,fun u h => hq.2.2 u (fun hh => hs u hh h)⟩
  have hn : z ∉ reached B P := by
    intro hin
    obtain ⟨u,hu',hu''⟩ := mem_reached.mp hin
    exact hs u hu' (hb z hu'')
  rw [fee,map_sub,map_add,map_smul,map_smul,ContinuousMap.sub_apply,
    ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,
    smul_eq_mul,smul_eq_mul,sub_nonpos,value_seen R _ _ _ _ _ hq.1 hn,
    value_located R _ _ _ _ hq.1,value_one R _ _ _ hq.1]
  exact he _ _ hu ha q hf n

theorem step_le (he : Entry R B S C δ) (hb : ∀ z, B z ⊆ S z)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx : Adjacent R P x) (hq : Intact P q) (n : ℕ) :
    value R (n+1) P x (balance B S C δ (insert x P)) q ≤
      value R (n+1) P x (balance B S C δ P) q := by
  rw [← sub_nonpos,← ContinuousMap.sub_apply,← map_sub]
  have hi := Finset.subset_insert x P
  refine (mono_succ _ _ _ hq.1 (fun T ht y => balance_inc hC hδ hi ht y)).trans ?_
  rw [map_smul,map_sum,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Finset.sum_nonpos fun z hz => entry_le he hb hx hq _ z hz)

theorem final_le (he : Entry R B S C δ) (hb : ∀ z, B z ⊆ S z)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx : Adjacent R P x) (hq : Intact P q) (n : ℕ) :
    value R n P x (finalValue B S C δ) q ≤ value R n P x (balance B S C δ P) q := by
  induction n generalizing P x q with
  | zero => rw [value_zero,value_zero]; exact le_rfl
  | succ n ih =>
    refine le_trans ?_ (step_le he hb hC hδ hx hq n)
    refine mono_step n P x hq.1 le_rfl fun y hy r hr hr' => ?_
    exact ih (.inr ⟨x,Finset.mem_insert_self ..,hy⟩) (hq.update hr hr')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
