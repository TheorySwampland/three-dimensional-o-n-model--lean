module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Interval

/-! Extract translated dense blocks from an exceptional set.
Both endpoints have room for every fixed delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length.Marked.Series (segment)

variable {l : ℕ} {δ a α H ρ C ε : ℝ} {E : Set ℕ}

structure Blocks (l : ℕ) (δ a : ℝ) (s z : ℕ → ℕ) : Prop where
  record : ∀ r, Record l (s r) δ
  large : ∀ r, r ≤ s r
  left : ∀ r, Nat.log 2 (s r) - ⌊a * (Nat.log 2 (s r):ℝ)⌋₊ ≤ z r
  right : ∀ r, z r + 4*8^r + 2*8^r ≤ Nat.log 2 (s r)

theorem blocks (ha : 0 < a) (h : ¬ Rare l δ a E) :
    ∃ (ζ : ℝ) (s z : ℕ → ℕ), 0 < ζ ∧ Blocks l δ a s z ∧
      ∀ r, ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z r + 2*8^r) (z r + 4*8^r) := by
  unfold Rare at h
  obtain ⟨ζ,h⟩ := not_forall.mp h
  obtain ⟨hζ,h⟩ := not_imp.mp h
  have hn : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    exact (eventually_ge_atTop (2^k)).mono fun _ h => Nat.le_log_of_pow_le (by decide) h
  have hw := (tendsto_nat_floor_mul_atTop a ha).comp hn
  have pick (r : ℕ) : ∃ s z : ℕ, Record l s δ ∧ r ≤ s ∧
      Nat.log 2 s - ⌊a * (Nat.log 2 s:ℝ)⌋₊ ≤ z ∧ z + 4*8^r + 2*8^r ≤ Nat.log 2 s ∧
      ζ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z + 2*8^r) (z + 4*8^r) := by
    obtain ⟨B,hB⟩ := segment E hζ (2*8^r)
    obtain ⟨s,hf,hs,hl,hu⟩ := ((not_eventually.mp h).and_eventually
      ((eventually_ge_atTop r).and ((hn.eventually_ge_atTop B).and
        (hw.eventually_ge_atTop B)))).exists
    obtain ⟨hr,he⟩ := not_imp.mp hf
    let n := Nat.log 2 s
    let N := ⌊a * (n:ℝ)⌋₊
    change B ≤ N at hu
    change B ≤ n at hl
    have hz : ζ * (↑(n-(n-N):ℕ):ℝ) ≤ count E (n-N) n :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n-(n-N) ≤ N by omega))
        hζ.le).trans (le_of_not_ge he)
    obtain ⟨u,hu₁,hu₂,hc⟩ := hB (n-N) n (by omega) hz
    refine ⟨s,u-2*8^r,hr,hs,?_,?_,?_⟩
    · change n-N ≤ u-2*8^r
      omega
    · change u-2*8^r+4*8^r+2*8^r ≤ n
      omega
    · rw [show u-2*8^r+4*8^r = u+2*8^r by omega,
        Nat.sub_add_cancel (show 2*8^r ≤ u by omega)]
      exact hc
  choose s z h₁ h₂ h₃ h₄ h₅ using pick
  exact ⟨ζ,s,z,hζ,⟨h₁,h₂,h₃,h₄⟩,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
