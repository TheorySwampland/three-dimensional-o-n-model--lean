module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition

/-! A single schedule for all fixed distances between two marked radii.
The cap keeps every field inside the shrinking mass window, including
fields whose indices lie outside the middle of a block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Filter
open Return (Schedule middle block_grows middle_shift)
open scoped Topology

variable {D p : ℝ} {n : ℕ → ℕ} {b : ℕ → Band} {x : ℕ → ℕ → ℝ}

def radius (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  let s := Nat.log 8 k
  min (n s - s) (start (n s) s + k + 2)

theorem middle_bounds {k : ℕ} (hk : k ∈ middle) :
    2 * 8^(Nat.log 8 k) ≤ k ∧ k < 4 * 8^(Nat.log 8 k) := by
  obtain ⟨s,hl,hu⟩ := hk
  rw [show Nat.log 8 k = s from Nat.log_eq_of_pow_le_of_lt_pow
    (by omega) (by rw [pow_succ]; omega)]
  exact ⟨hl,hu⟩

theorem at_middle (hn : ∀ s, 4*8^s + 2*s + 2 ≤ n s) {k d : ℕ}
    (hk : k ∈ middle) (hd : d ≤ Nat.log 8 k) :
    radius n k = start (n (Nat.log 8 k)) (Nat.log 8 k) + k + 2 ∧
    radius n k + d ≤ n (Nat.log 8 k) - Nat.log 8 k := by
  have hu := (middle_bounds hk).2
  have he := hn (Nat.log 8 k)
  unfold radius start
  dsimp only
  omega

def schedule (hn : ∀ s, 4*8^s + 2*s + 2 ≤ n s)
    (hm : ∀ s, (2:ℝ)^(n s) * m (b s) ≤ D) : Schedule D where
  b k := b (Nat.log 8 k)
  u := radius n
  grows := by
    refine tendsto_atTop_mono (f := Nat.log 8) ?_ block_grows
    intro k
    have hk := Nat.log_le_self 8 k
    have he := hn (Nat.log 8 k)
    unfold radius
    dsimp only
    omega
  window := by
    intro k
    refine dyadic_mono (in_band (b (Nat.log 8 k)).property) ?_ (hm (Nat.log 8 k))
    exact (min_le_left ..).trans (Nat.sub_le ..)
  vanishing := by
    have ht : Tendsto (fun k => D / (2:ℝ)^(Nat.log 8 k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1:ℝ) < 2)).comp block_grows)
    refine squeeze_zero (fun k => mul_nonneg (by positivity)
      (m_nonneg (in_band (b (Nat.log 8 k)).property))) (fun k => ?_) ht
    let s := Nat.log 8 k
    have he := hn s
    have hr : radius n k + s ≤ n s := by
      have hl : radius n k ≤ n s - s := min_le_left ..
      omega
    rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
    exact dyadic_mono (in_band (b s).property) hr (hm s)
  moves := by
    intro d
    filter_upwards [middle_shift d, eventually_ge_atTop d,
      block_grows.eventually_ge_atTop d] with k hkd hk hd he
    obtain ⟨ha,hb⟩ := hkd he
    obtain ⟨hu,hl⟩ := at_middle hn he hd
    refine ⟨congrArg b ha,?_,congrArg b hb,?_⟩ <;>
      simp only [radius,ha,hb] at hu hl ⊢ <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
