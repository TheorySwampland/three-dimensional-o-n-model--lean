module

public import UniqueCFT.Entropy.WordPhysical

/-! # Measurements of a pulse table at one geometry

Merge, locality and growth use finite single-step extensions. The
contact comparison keeps the conditioning disk fixed at each cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {c : ℝ → ℝ → ℝ} {h b : ℝ}

/-- Read the algebra on a fixed table before introducing the straight-arm law. -/
theorem actual (T : Path.Table Ω c h b) (v : Vacuum Ω) :
    MergeLaw T.loss ∧ Local (net T.loss T.signed) ∧ Growth (net T.loss T.signed ∘ pulses) := by
  have hd : MergeLaw T.loss := v.chain.mergeLaw v.symmetric T.cuts (T.finite v)
  obtain ⟨K,hK,hp⟩ := T.extend
  obtain ⟨C,hc⟩ := T.coarse
  have hb (p : Path) (i : Stroke) : T.loss p [i] ≤ K * (1 + p.length : ℝ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp p i)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK (add_nonneg zero_le_one (Nat.cast_nonneg _))))
  exact ⟨hd,Openings.local T.openings v.chain v.dual hd,(quadratic_net hd hK hb hc.quadratic).growth⟩

/-- The disk can depend on the cut but both readings within that
comparison take place at one disk in a single vector state. -/
theorem monotone (hΩ : ‖Ω‖ = 1) {d : Path → Path → ℝ}
    (h : ∀ u p q v : Path, ∃ (D : VonNeumannAlgebra H) (a b : Contact Ω D),
      d p q = a.amount ∧ d (u ++ p) (q ++ v) = b.amount ∧
        a.left ≤ b.left ∧ a.right ≤ b.right) :
    ∀ u p q v : Path, d p q ≤ d (u ++ p) (q ++ v) := by
  intro u p q v
  obtain ⟨_,a,b,ha,hb,hl,hr⟩ := h u p q v
  exact ha.trans_le ((Contact.monotone hΩ hl hr).trans_eq hb.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
