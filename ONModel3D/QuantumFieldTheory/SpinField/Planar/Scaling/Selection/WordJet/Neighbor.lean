module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Errors

/-! Passing from individual estimates at adjacent depths to the
common-depth cost used in the meeting argument. The length threshold
and the growth budget are selected independently of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Filter Finset Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {k : ℕ} {B L c : ℝ}
    {v : ℕ → ι → ℝ} {t : ι → ℝ}

/-- The input has no growth parameter for mixed positive coefficients.
It suffices to estimate each single coefficient to order four times
the degree, even when the length grows logarithmically. -/
theorem neighbor (ha : Meet.PositiveScale l a) (hb : 1 ≤ B) (hc : 0 < c)
    (h : ∀ᶠ D : ℕ in atTop, ∃ K ≥ (0:ℝ), ∀ᶠ s in l,
      ∃ n ≥ Meet.depth a D s, ∃ p : ℕ → ℝ,
        p (Meet.depth a D s) = v D s ∧ ‖p n - t s‖ ≤ K * exp (-c*n) ∧
        ∀ j ∈ Ico (Meet.depth a D s) n, ∃ u : Step,
          (u.legs.card : ℝ) ≤ L * Meet.window a s ∧ u.Family k B (exp (c*j)) ∧
          u.Errors k (exp (-4*c*j)) ∧ p j = u.left k ∧ p (j+1) = u.right k) :
    Meet.Adjacent l a v t := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (Step.valid_eventually (B := B) k hc)
  refine adjacent (k := k) (L := L) ha hb hc ?_
  filter_upwards [h, eventually_ge_atTop J,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop L] with D hD hDJ hL
  obtain ⟨K, hK, hs⟩ := hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [hs, ha.large] with s hs hw
  obtain ⟨n, hn, p, hp, he, hu⟩ := hs
  refine ⟨n, hn, p, hp, he, fun j hj => ?_⟩
  obtain ⟨u, hl, hf, hd, h₁, h₂⟩ := hu j hj
  have hlow := (Meet.lower_depth a D s).trans (Nat.cast_le.mpr (mem_Ico.mp hj).1)
  have h₀ : (D : ℝ) ≤ j := (le_mul_of_one_le_right (Nat.cast_nonneg _) hw).trans hlow
  have hlen : (u.legs.card : ℝ) ≤ j :=
    hl.trans ((mul_le_mul_of_nonneg_right hL (zero_le_one.trans hw)).trans hlow)
  exact ⟨u, hJ j (hDJ.trans (Nat.cast_le.mp h₀)) u (Nat.cast_le.mp hlen) hf hd, hl, h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
