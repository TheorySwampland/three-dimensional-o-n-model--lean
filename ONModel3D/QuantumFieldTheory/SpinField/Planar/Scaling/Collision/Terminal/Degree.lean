module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Apply the two-copy count to the full collision law. The one-leg
inequality supplies the absence of gaps below the terminal charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ s : ℝ}
  {b : ℕ → ℝ} {d k : ℕ}

theorem Degree.positive_iff (hd : Degree b d) : 0 < b k ↔ k ≤ d := by
  refine ⟨fun hk => le_of_not_gt fun h => hk.ne' (hd.zero k h), hd.positive k⟩

theorem Degree.zero_iff (hd : Degree b d) : b k = 0 ↔ d < k :=
  ⟨fun hk => lt_of_not_ge fun h => (hd.positive k h).ne' hk, hd.zero k⟩

theorem Degree.unique {e : ℕ} (hd : Degree b d) (he : Degree b e) : d = e :=
  le_antisymm (he.positive_iff.mp (hd.positive d le_rfl))
    (hd.positive_iff.mp (he.positive e le_rfl))

/-- The parameter s represents the square root of the far-leg ratio.
The coefficient argument also works at s = 0. -/
theorem degree (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b)
    (_hs : 0 < s) (hs' : s < 1) (hc : Comparison b s) :
    ∃ d : ℕ, Degree b d ∧ (d : ℝ) * (1 - s) ≤ 1 :=
  degree_of_comparison (hb.nonneg h) hb.zero (hb.one hu) (hb.succ_le h hu) hs' hc

theorem Degree.bound (hd : Degree b d) (hn : ∀ i, 0 ≤ b i) (hs : s < 1)
    (hc : Comparison b s) : (d : ℝ) ≤ 1 / (1 - s) :=
  (le_div_iff₀ (sub_pos.mpr hs)).mpr (hc.bound hn (hd.positive _ le_rfl))

theorem Degree.double (hd : Degree b 1) (hb : CollisionLaw μ Δ b) : DoubleCollision μ :=
  hb.double (hd.zero 2 (by decide))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
