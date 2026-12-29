module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip

/-! # Fixed row supports for separated physical strips -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter UniqueCFT.Entropy

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
  {Q P : Patch} {X Y : Ultra.operators Wave.Layer} {j : Fin 2} {σ δ : ℝ}

/-- Bounded strip readings have fixed finite supports in almost every row.
The fixed supports inherit the same coordinate gap as the original patches. -/
theorem rows_of_strip (hQ : Framed (nested U W) t Q) (hP : Framed (nested U W) t P)
    (hgap : ∀ᶠ p : Index in nested U W, ∀ x ∈ Q p.1 p.2.1, ∀ y ∈ P p.1 p.2.1,
      δ * Real.exp (t p.1) ≤ σ * ((y j : ℝ) - (x j : ℝ)))
    (hX : Wave.On (nested U W) Q X) (hY : Wave.On (nested U W) P Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U, ∃ B E : Finset Sweep.Site,
      rowOn W X i B ∧ rowOn W Y i E ∧
        (∀ x ∈ B, ∀ k : Fin 2, |(x k : ℝ)| ≤ C * Real.exp (t i)) ∧
        (∀ y ∈ E, ∀ k : Fin 2, |(y k : ℝ)| ≤ C * Real.exp (t i)) ∧
        ∀ x ∈ B, ∀ y ∈ E, δ * Real.exp (t i) ≤ σ * ((y j : ℝ) - (x j : ℝ)) := by
  have hQstable := hQ.stabilizes
  have hPstable := hP.stabilizes
  obtain ⟨A, hA, hA'⟩ := hQ
  obtain ⟨D, _, hD'⟩ := hP
  refine ⟨max A D, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hQstable, hPstable, eventually_nested.mp hA',
    eventually_nested.mp hD', eventually_nested.mp hgap, eventually_nested.mp hX,
    eventually_nested.mp hY] with i hB hE ha hd hg hx hy
  obtain ⟨B, hB⟩ := hB
  obtain ⟨E, hE⟩ := hE
  refine ⟨B, E, ?_, ?_, ?_⟩
  · filter_upwards [hB, hx] with q hb h
    subst B
    exact h
  · filter_upwards [hE, hy] with q he h
    subst E
    exact h
  have he : ∀ᶠ q : ℕ × ℕ in W,
      (∀ x ∈ B, ∀ k : Fin 2, |(x k : ℝ)| ≤ A * Real.exp (t i)) ∧
      (∀ y ∈ E, ∀ k : Fin 2, |(y k : ℝ)| ≤ D * Real.exp (t i)) ∧
      ∀ x ∈ B, ∀ y ∈ E, δ * Real.exp (t i) ≤ σ * ((y j : ℝ) - (x j : ℝ)) := by
    filter_upwards [hB, hE, ha, hd, hg] with q hb he hq hp hgap
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hb] using hq
    · simpa only [he] using hp
    · simpa only [hb, he] using hgap
  obtain ⟨_, hA, hD, hp⟩ := he.exists
  exact ⟨fun x hx k => (hA x hx k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    fun y hy k => (hD y hy k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le), hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
