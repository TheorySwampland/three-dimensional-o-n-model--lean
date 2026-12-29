module

public import UniqueCFT.Entropy.WordProduct
public import UniqueCFT.Entropy.WordConditional
import Mathlib.Tactic.Ring

/-! Each nonempty row prefix is a finite matrix factor. Adding one probe
uses the finite-factor chain rule against an arbitrary commuting receiver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {F : ℕ → VonNeumannAlgebra H} {B : VonNeumannAlgebra H}

def joinedPrefix (F : ℕ → VonNeumannAlgebra H) : ℕ → VonNeumannAlgebra H
  | 0 => F 0
  | n+1 => join (joinedPrefix F n) (F (n+1))

theorem prefix_le {n : ℕ} (h : ∀ i ≤ n, F i ≤ B) : joinedPrefix F n ≤ B := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    exact join_le.mpr ⟨ih (fun i hi => h i (hi.trans (Nat.le_succ n))), h (n+1) le_rfl⟩

theorem le_prefix {i n : ℕ} (h : i ≤ n) : F i ≤ joinedPrefix F n := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact le_rfl
  | succ n ih =>
    rcases lt_or_eq_of_le h with h' | rfl
    · exact (ih (Nat.le_of_lt_succ h')).trans (le_join_left _ _)
    · exact le_join_right _ _

theorem prefix_factor (hΩ : ‖Ω‖ = 1) (hF : ∀ i, Factor (F i))
    {n : ℕ} (ha : ∀ i ≤ n, ∀ j < i, Apart (F j) (F i)) : Factor (joinedPrefix F n) := by
  have : Nontrivial H := ⟨Ω,0,by intro h; simp [h] at hΩ⟩
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    have h := ih (fun i hi => ha i (hi.trans (Nat.le_succ n)))
    exact h.join_factor (hF (n+1))
      (prefix_le fun j hj => ha (n+1) le_rfl j (Nat.lt_succ_of_le hj))

def prefixInfo (Ω : H) (F : ℕ → VonNeumannAlgebra H) (B : VonNeumannAlgebra H) : ℕ → ℝ
  | 0 => 0
  | n+1 => mutualInfo Ω (joinedPrefix F n) B

def previousInfo (Ω : H) (F : ℕ → VonNeumannAlgebra H) : ℕ → ℝ
  | 0 => 0
  | n+1 => mutualInfo Ω (F (n+1)) (joinedPrefix F n)

def nextInfo (Ω : H) (F : ℕ → VonNeumannAlgebra H) (B : VonNeumannAlgebra H) : ℕ → ℝ
  | 0 => mutualInfo Ω (F 0) B
  | n+1 => mutualInfo Ω (F (n+1)) (join B (joinedPrefix F n))

theorem prefix_chain (hΩ : ‖Ω‖ = 1) (hc : FiniteChain Ω) (hF : ∀ i, Factor (F i))
    {i : ℕ} (ha : ∀ k ≤ i, ∀ j < k, Apart (F j) (F k))
    (hb : ∀ j ≤ i, Apart B (F j)) :
    prefixInfo Ω F B (i+1) + previousInfo Ω F i = prefixInfo Ω F B i + nextInfo Ω F B i := by
  cases i with
  | zero => simp only [prefixInfo,joinedPrefix,previousInfo,nextInfo,zero_add,add_zero]
  | succ i =>
    have hba : Apart B (joinedPrefix F i) := Apart.symm (show Apart (joinedPrefix F i) B from
      prefix_le fun j hj => (hb j (hj.trans (Nat.le_succ i))).symm)
    have hi : Apart (joinedPrefix F i) (F (i+1)) :=
      prefix_le fun j hj => ha (i+1) le_rfl j (Nat.lt_succ_of_le hj)
    have he := hc (prefix_factor hΩ hF (fun k hk => ha k (hk.trans (Nat.le_succ i)))) (hF (i+1)) hi hba (hb (i+1) le_rfl)
    simp only [prefixInfo,previousInfo,nextInfo]
    rw [joinedPrefix,he]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
