module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Control

/-! The spectral bins in terms of their widths. Only deterministic witnesses are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


open Matrix

structure Bins {I : Type} [Fintype I] (d : Data I) (M L : ℝ) where
  m : ℕ
  w : ℕ → ℝ
  bin : I → ℕ
  card : (m : ℝ) + 1 ≤ L
  mem : ∀ i, bin i ≤ m
  lower : ∀ r ≤ m, M / L ^ 4 ≤ w r
  upper : ∀ r ≤ m, w r ≤ 2
  first : w 0 ≤ M / L ^ 2
  quadratic : ∀ r ≤ m, ∀ c : I → ℝ, 0 ≤ c → (∀ i, bin i ≠ r → c i = 0) →
    c ⬝ᵥ d.K *ᵥ c ≤ 8 * w r ^ 2 * (∑ i, c i) ^ 2 + L ^ 20 / M ^ 4 * ∑ i, c i ^ 2

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.width (i : I) : ℝ := b.w (b.bin i)

def Bins.power (i : I) : ℝ := if b.bin i = 0 then 0 else b.width i ^ 4

def Bins.defect (i j : I) : ℝ := max (d.K i j - 4 * (b.width i * b.width j)) 0

def Bins.Typical (i : I) : Prop := M / 2 ≤ d.x i ∧ d.x i ≤ 2 * M ∧ b.bin i = 0

def Bins.Retained (i j : I) : Prop := d.K i j ≤ 8 * (b.width i * b.width j)

theorem Bins.power_nonneg (i : I) : 0 ≤ b.power i := by
  unfold Bins.power
  split <;> positivity

theorem Groups.bins {E F : ℝ} (hg : Groups d.K M L E F) :
    ∃ b : Bins d M L, (∑ i, b.power i) ≤ E ∧ (∑ i, ∑ j, b.defect i j ^ 2) ≤ F := by
  obtain ⟨m, v, bin, hc, hm, hn, hl, hu, hf, hq, he, hd⟩ := hg
  let b : Bins d M L := ⟨m, fun r => Real.sqrt (v r), bin, hc, hm, hl, hu, hf, by
    intro r hr c hc' hm'
    rw [Real.sq_sqrt (hn r hr)]
    exact hq r hr c hc' hm'⟩
  refine ⟨b, le_trans (le_of_eq ?_) he, le_trans (le_of_eq ?_) hd⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Bins.power, Bins.width, b, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (hn _ (hm i))]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Bins.defect, Bins.width, b, Real.sqrt_mul (hn _ (hm i))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
