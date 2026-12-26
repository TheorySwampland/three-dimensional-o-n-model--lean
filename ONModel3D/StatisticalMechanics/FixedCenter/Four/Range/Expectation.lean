module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Average

/-! Averaging the deterministic budget. In the direct probability application
the vanishing sample errors leave room for the common truncation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Moderate Upper
open Variance (Tame chance)

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+}
  {p : ℝ} {H : (Vertex T → Spin N) → ℝ}

variable {U V E F A X : Rank.Outcome T N}

theorem averaged_allowance (hH : Continuous H)
    (hu : ∀ ω, Tame (U ω)) (hv : ∀ ω, Tame (V ω))
    (he : ∀ ω, Tame (E ω)) (hf : ∀ ω, Tame (F ω))
    (ha : ∀ ω, Tame (A ω)) (hx : ∀ ω, Tame (X ω))
    (n h t M z σ δ : ℝ) :
    Averaged p H (fun ω τ =>
      allowance n h t M z σ (U ω τ) (V ω τ) (E ω τ) (F ω τ) (A ω τ) (X ω τ) δ)
      (allowance n h t M z σ (chance p H U) (chance p H V) (chance p H E)
        (chance p H F) (chance p H A) (chance p H X) δ) := by
  have hu' := averaged p H hu
  have hv' := averaged p H hv
  have he' := averaged p H he
  have hf' := averaged p H hf
  have ha' := averaged p H ha
  have hx' := averaged p H hx
  have h₁ := (Averaged.const p hH (n * (t / M) + δ)).add (hx'.scale (z / M + M)) hH
  have h₂ := ((Averaged.const p hH n).add (he'.div (M ^ 4)) hH).add (hf'.scale (M ^ 2)) hH
  have h₃ := (h₁.add (he'.div M) hH).add (h₂.scale (h / (z ^ 2 * M ^ 3))) hH
  exact ((h₃.add (hu'.scale (h * M)) hH).add (hv'.scale (M ^ 2 / σ)) hH).add
    (ha'.scale σ) hH

variable {d : (T → Bool) → (Vertex T → Spin N) → Data T}
  {n u α h t M z σ L δ : ℝ}

omit [DecidableEq T] in
theorem estimate_add {D : Data T} (g : Control D u h M z t L)
    (hs : 0 < σ) (hd : 0 ≤ δ) (hD : samplingError h D = 0)
    {U V E F : ℝ} (hn : Normal D.K U V) (hg : Groups D.K M L E F) :
    expense h t M D + δ ≤ L ^ 80 *
      allowance (Fintype.card T) h t M z σ U V E F (∑ i, D.A i) (tail M D.x) δ := by
  have h₁ := g.pointwise hs hn hg
  rw [hD, allowance_eq] at h₁
  rw [allowance_eq]
  refine (add_le_add h₁ (le_mul_of_one_le_left hd (one_le_pow₀ g.one (n := 80)))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
