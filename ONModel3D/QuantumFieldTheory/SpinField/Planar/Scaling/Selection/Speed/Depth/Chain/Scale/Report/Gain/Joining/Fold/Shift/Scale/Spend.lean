module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Capacity
import Mathlib.Tactic.Linarith

/-! Choose the precision of the large-panel estimate only after all polynomial costs are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale

open Filter Real Meet
variable {l : Filter ℕ} {a F G : ℕ → ℝ} {c d D B : ℝ} {k N m M : ℕ}

theorem Bounded.spend (h : Bounded l a F) (ha : PositiveScale l a) (k : ℕ) :
    ∃ p : ℕ, ∀ᶠ s in l, F s*a s^p ≤ exp (-(((k+1:ℕ):ℝ)*window a s)) := by
  obtain ⟨d,_,h⟩ := h
  obtain ⟨p,hp⟩ := exists_nat_ge (2*(d+((k+1:ℕ):ℝ)))
  refine ⟨p,?_⟩
  filter_upwards [h,ha.pos,ha.window_top.eventually_ge_atTop 2] with s hs ht hl
  refine (mul_le_mul_of_nonneg_right hs.2 (pow_nonneg ht.le p)).trans ?_
  have he : a s^p = exp ((p:ℝ)*log (a s)) := by rw [exp_natCast_mul,exp_log ht]
  rw [he,← exp_add,exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ window a s)
  have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) p)
  unfold window at *
  linarith only [h₁,h₂]

theorem consume (ha : PositiveScale l a) (hF : Bounded l a F) (hG : Rapid l a G)
    (k : ℕ) : ∃ p : ℕ, ∀ᶠ s in l, F s*a s^p + G s ≤ a s^k := by
  obtain ⟨p,hp⟩ := hF.spend ha k
  refine ⟨p,?_⟩
  filter_upwards [hp,hG (↑(k+1:ℕ)) (Nat.cast_nonneg _),ha.pos,Lattice.absorb ha 2 k]
    with s hs ht hu hv
  have hb := Lattice.accuracy hu (k+1)
  exact (add_le_add (hs.trans hb) (ht.2.trans hb)).trans (by rwa [two_mul] at hv)

theorem simultaneous (ha : PositiveScale l a) (hF : Bounded l a F) (hG : Bounded l a G) :
    ∃ H ≥ (0:ℝ), ∀ᶠ s in l, F s ≤ exp (H*window a s) ∧ G s ≤ exp (H*window a s) := by
  obtain ⟨H,hH,h⟩ := hF.add hG ha
  obtain ⟨_,_,hf⟩ := hF
  obtain ⟨_,_,hg⟩ := hG
  refine ⟨H,hH,?_⟩
  filter_upwards [h,hf,hg] with s hs ht hu
  exact ⟨(le_add_of_nonneg_right hu.1).trans hs.2,(le_add_of_nonneg_left ht.1).trans hs.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale
end
