module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Interior
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The two powers of the ratios of radii do not involve the magnetic
normalization. The force estimate may use the smaller magnetic cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

/-- Uniform constants for the three contributions to the work.
All entries are real numbers independent of the word and the scale. -/
structure Rates where
  B : ℝ
  D : ℝ
  κ : ℝ
  ε : ℝ
  C : ℝ
  P : ℝ
  F : ℝ
  G : ℝ
  inner : 1 ≤ B
  magnetic : 1 ≤ D
  near : 0 < κ
  far : 0 < ε
  exterior : 0 < C
  outer : 0 < P
  force : 0 < F
  localize : 0 < G

def budget (b : Rates) (n : ℕ) (E Y X T L δ ρ Z W : ℝ) : ℝ :=
  b.F * (1+n:ℝ)^2 * T^5 * Y * (b.G*W)^n +
  b.C * E * L * (b.P*Z)^n * δ^b.ε +
  n * (9 * 300^3 * (84+72*X) * (b.B * E * (b.D*Z)^n)) * ρ^b.κ

variable {b : Rates} {n : ℕ} {E Y X T L δ ρ Z W s T' L' δ' ρ' Z' W' : ℝ}

theorem budget_nonneg (b : Rates) (n : ℕ) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) :
    0 ≤ budget b n E Y X T L δ ρ Z W := by
  have := b.inner
  have := b.magnetic
  have := b.exterior
  have := b.outer
  have := b.force
  have := b.localize
  unfold budget
  positivity

theorem budget_scale (b : Rates) (n : ℕ) (E Y X T L δ ρ Z W s : ℝ) :
    s^n * budget b n E Y X T L δ ρ Z W =
      budget b n E Y X T L δ ρ (s*Z) (s*W) := by
  simp only [budget,mul_pow]
  ring

theorem budget_mono (b : Rates) (n : ℕ) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hX : 0 ≤ X) (hT : 0 ≤ T) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (ht : T ≤ T') (hl : L ≤ L') (hd : δ ≤ δ') (hr : ρ ≤ ρ') (hz : Z ≤ Z') (hw : W ≤ W') :
    budget b n E Y X T L δ ρ Z W ≤ budget b n E Y X T' L' δ' ρ' Z' W' := by
  have := b.inner
  have := b.magnetic
  have := b.near
  have := b.far
  have := b.exterior
  have := b.outer
  have := b.force
  have := b.localize
  have := hT.trans ht
  have := hL.trans hl
  have := hδ.trans hd
  have := hρ.trans hr
  have := hZ.trans hz
  have := hW.trans hw
  unfold budget
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
