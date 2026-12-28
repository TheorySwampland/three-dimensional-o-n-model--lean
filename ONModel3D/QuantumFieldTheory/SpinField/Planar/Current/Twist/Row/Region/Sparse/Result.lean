module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Obstruction

/-! A fixed-distance comparison on every interior pair forces all
exceptional sharp-box deficits to have zero density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter
open Scaling.Thermal.Length.Return (block_grows middle_shift)
open Scaling.Thermal.Length.Marked (Wide WidePairs)
open Scaling.Thermal.Length.Marked.Series (middle_bounds)

variable {l : ℕ} {δ a α H ρ C ε : ℝ} {s z : ℕ → ℕ}

theorem Blocks.pairs (hb : Blocks l δ a s z) (ha : 0 < a) (ε : ℝ)
    (hc : Compared l δ a α H ρ C) :
    WidePairs (row z) (marks z (bad α H ε)) α ρ C := by
  intro d hd
  obtain ⟨L,hL⟩ := hc d hd
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono hb.large tendsto_id
  filter_upwards [(hs.comp block_grows).eventually hL, block_grows.eventually_ge_atTop L,
    eventually_ge_atTop d, middle_shift d] with k h hk hkd ht he hi
  let r := Nat.log 8 k
  let j := index z k
  let i := index z (k-d)
  have hij : i + d = j := by
    simp only [i,j,index,(ht he.1).2]
    omega
  have h₁ := hb.left r
  have h₂ := hb.right r
  have h₃ : k < 4*8^r := (middle_bounds he.1).2
  have h₄ := (middle_bounds hi.1).1
  rw [(ht he.1).2] at h₄
  change 2*8^r ≤ k-d at h₄
  have hr : r < 8^r := Nat.lt_pow_self (by decide)
  change L ≤ r at hk
  have hj : j = z r + k := rfl
  change Wide α ρ C critical (j+2-2-d) (j+2-2)
  rw [Nat.add_sub_cancel, show j-d=i by omega]
  have hx : j + L ≤ Nat.log 2 (s r) := by omega
  refine h (hb.record r) i j hij (by omega) hx ?_ hi.2.1 he.2.1
  change (↑(Nat.log 2 (s r) - j : ℕ):ℝ) ≤ a * (Nat.log 2 (s r):ℝ)
  exact (Nat.cast_le.mpr (show Nat.log 2 (s r) - j ≤
    ⌊a * (Nat.log 2 (s r):ℝ)⌋₊ by omega)).trans (Nat.floor_le (by positivity))

theorem Compared.rare (hc : Compared l δ a α H ρ C)
    (ha : 0 < a) (hα : 0 < α) (hH : 0 < H) (hε : 0 < ε)
    (hρ : 3/2 < ρ) (hr : ρ < 3) (hC : 1 ≤ C) :
    Rare l δ a (bad α H ε) := by
  by_contra h
  obtain ⟨ζ,s,z,hζ,hb,he⟩ := blocks ha h
  exact obstruct hα hH hε hρ hr hC hζ he (hb.pairs ha ε hc)

theorem quiet_input (ha : 0 < a) (hα : 0 < α) (hρ : 3/2 < ρ) (hr : ρ < 3)
    (hc : ∀ H > (0:ℝ), ∃ C ≥ (1:ℝ), Compared l δ a α H ρ C) :
    QuietInput l δ a α := by
  intro H hH ε hε
  obtain ⟨C,hC,he⟩ := hc H hH
  exact he.rare ha hα hH hε hρ hr hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
