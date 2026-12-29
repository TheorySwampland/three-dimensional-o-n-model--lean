module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Radix

/-! Prescribing two new balanced digits at one site does not alter the
digits already prescribed at any site. Periodic allocation puts such
a pair in every sufficiently long subinterval, for all sites at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Stress.Fixed.Construction.Mesh.Root.Block (width)

def doubleZero (m t : ℕ) (x : Site) : Prop :=
  digit m t x = 0 ∧ digit m (t+1) x = 0

theorem digit_at_ancestor (m t l : ℕ) (x : Site) :
    digit m (l+t) x = digit m l (ancestor m t x) := by
  rw [digit,ancestor_add]
  rfl

private theorem schedule (m : ℕ) {q : ℕ} (hq : 0 < q) (x : Fin q → Site) (k : ℕ) :
    ∃ a : Site, ∀ t < k, ∀ i : Fin q, t % q = i.val → doubleZero m (2*t) (x i+a) := by
  induction k with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    let i : Fin q := ⟨k % q,Nat.mod_lt _ hq⟩
    let y := -ancestor m (2*k) (x i+a)
    refine ⟨a+(width m)^(2*k) • y,fun t ht j hj => ?_⟩
    have he (l : ℕ) (hl : l < 2*k) : digit m l (x j+(a+(width m)^(2*k) • y)) =
        digit m l (x j+a) := by
      rw [← add_assoc,digit_shift hl]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h|rfl
    · obtain ⟨h₀,h₁⟩ := ha t h j hj
      exact ⟨(he _ (by omega)).trans h₀,(he _ (by omega)).trans h₁⟩
    have hji : j = i := Fin.ext hj.symm
    subst j
    have hs : ancestor m (2*t) (x i+(a+(width m)^(2*t) • y)) = 0 := by
      rw [← add_assoc,ancestor_shift,show y = -ancestor m (2*t) (x i+a) from rfl,add_neg_cancel]
    constructor
    · have hh := digit_at_ancestor m (2*t) 0 (x i+(a+(width m)^(2*t) • y))
      rw [zero_add,hs,digit_zero] at hh
      exact hh
    · rw [add_comm (2*t) 1,digit_at_ancestor,hs,digit_zero]

private theorem next_slot {q : ℕ} (hq : 0 < q) (i : Fin q) (a : ℕ) :
    ∃ b : ℕ, a ≤ b ∧ b < a+q ∧ b % q = i.val := by
  let t := a/q*q+i.val
  have hi := i.isLt
  have hd := Nat.mod_add_div a q
  have hm := Nat.mod_lt a hq
  have ht : t % q = i.val := by
    dsimp only [t]
    rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hi]
  by_cases h : a ≤ t
  · refine ⟨t,h,?_,ht⟩
    dsimp only [t]
    rw [Nat.mul_comm (a/q) q]
    omega
  · refine ⟨t+q,?_,?_,by simpa only [Nat.add_mod_right] using ht⟩
    · dsimp only [t]
      rw [Nat.mul_comm (a/q) q]
      omega
    · omega

theorem common_translation (m k : ℕ) {q : ℕ} (x : Fin q → Site) :
    ∃ a ∈ box (radius m k), ∀ i : Fin q, ∀ start len : ℕ, start+len ≤ k →
      2*q+2 ≤ len → ∃ t, start ≤ t ∧ t+1 < start+len ∧ doubleZero m t (x i+a) := by
  by_cases hq : q = 0
  · subst q
    refine ⟨residue m k 0,residue_mem ..,fun i => i.elim0⟩
  have hq' : 0 < q := Nat.pos_of_ne_zero hq
  obtain ⟨a,ha⟩ := schedule m hq' x (k/2)
  refine ⟨residue m k a,residue_mem ..,fun i start len hk hl => ?_⟩
  obtain ⟨b,hlo,hhi,hslot⟩ := next_slot hq' i ((start+1)/2)
  have hleft : start ≤ 2*b := by omega
  have hright : 2*b+1 < start+len := by omega
  have hb : b < k/2 := by omega
  obtain ⟨h₀,h₁⟩ := ha b hb i hslot
  have he (t : ℕ) (ht : t < k) : digit m t (x i+residue m k a) = digit m t (x i+a) := by
    unfold residue
    rw [sub_eq_add_neg,← add_assoc,← smul_neg,digit_shift ht]
  exact ⟨2*b,hleft,hright,(he _ (by omega)).trans h₀,(he _ (by omega)).trans h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
