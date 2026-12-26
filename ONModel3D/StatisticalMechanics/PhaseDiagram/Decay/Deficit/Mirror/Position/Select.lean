module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position.Remove

/-! A positive fraction of the isolated labels has a common vacant coordinate and the same kind of insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position

open Finset

open Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {ρ u : ℕ} {c : Fin 3}

variable {τ X : ℝ} {q : ℕ}

theorem directions (hd : 12*(u:ℝ) ≤ X^τ) (D : Finset (Tag f n)) (ξ : Tag f n → Site) :
    ∃ c : Fin 3, c ≠ 0 ∧ #(isolated τ X D ξ) ≤ 2 * #(lonely D ξ c u) := by
  have he : isolated τ X D ξ ⊆ lonely D ξ 1 u ∪ lonely D ξ 2 u := by
    intro a ha
    obtain ⟨ha,c,hc,hh⟩ := mem_filter.1 ha
    have hl : a ∈ lonely D ξ c u := mem_filter.2 ⟨ha,fun j hj hne => by
      exact_mod_cast hd.trans (hh j hj hne)⟩
    fin_cases c
    · exact (hc rfl).elim
    · exact mem_union_left _ hl
    · exact mem_union_right _ hl
  have := (card_le_card he).trans (card_union_le _ _)
  rcases le_total #(lonely D ξ 1 u) #(lonely D ξ 2 u) with hl | hl
  · exact ⟨2,by decide,by omega⟩
  · exact ⟨1,by decide,by omega⟩

theorem select (hd : 12*(u:ℝ) ≤ X^τ)
    (ht : 100*q*#(D ∩ A.except n) < #D) (hl : #D ≤ q * #(isolated τ X D ξ)) :
    ∃ c : Fin 3, c ≠ 0 ∧
      ((∃ F : Finset (Fin f), #D ≤ 8*q*#F ∧ ∀ t ∈ F, Vacant A D ξ c u (.inl t)) ∨
      (∃ S : Finset (Fin n), #D ≤ 8*q*#S ∧ ∀ t ∈ S, Vacant A D ξ c u (.inr t))) := by
  obtain ⟨c,hc,he⟩ := directions hd D ξ
  let U := kept A D ξ c u
  have h₁ : #(isolated τ X D ξ) ≤ 2*(#U + 3 * #(D ∩ A.except n)) :=
    he.trans (Nat.mul_le_mul_left _ kept_card)
  have h₂ := hl.trans (Nat.mul_le_mul_left _ h₁)
  rw [mul_left_comm,mul_add,mul_left_comm q 3] at h₂
  rw [mul_assoc] at ht
  have h₃ : #D ≤ 4 * (q * #U) := by omega
  refine ⟨c,hc,?_⟩
  have h₄ : #U.toLeft + #U.toRight = #U := card_toLeft_add_card_toRight
  rcases le_total #U.toLeft #U.toRight with hh | hh
  · right
    have h₅ := Nat.mul_le_mul_left q (show #U ≤ 2*#U.toRight by omega)
    rw [mul_left_comm] at h₅
    exact ⟨U.toRight,by rw [mul_assoc]; omega,fun _ hj => kept_vacant (mem_toRight.1 hj)⟩
  · left
    have h₅ := Nat.mul_le_mul_left q (show #U ≤ 2*#U.toLeft by omega)
    rw [mul_left_comm] at h₅
    exact ⟨U.toLeft,by rw [mul_assoc]; omega,fun _ hj => kept_vacant (mem_toLeft.1 hj)⟩

def width (x : ℝ) := ⌊x/12⌋₊

theorem width_le {x : ℝ} (hx : 0 ≤ x) : 12*(width x:ℝ) ≤ x := by
  unfold width
  linarith [Nat.floor_le (show (0:ℝ) ≤ x/12 by positivity)]

theorem width_ge {x : ℝ} (hx : 24*(room K b:ℝ) ≤ x) :
    room K b ≤ width x ∧ x ≤ 24*(width x:ℝ) := by
  have hr : 1 ≤ room K b := by unfold room; omega
  have hw : room K b ≤ width x := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) (room K b)])
  have hh : (1:ℝ) ≤ width x := by exact_mod_cast hr.trans hw
  exact ⟨hw,by unfold width at *; linarith [Nat.lt_floor_add_one (x/12)]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Position
end
