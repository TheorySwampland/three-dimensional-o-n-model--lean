module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Forcing

/-! Uniform positive-degree bounds with an exponentially small field error away from the first endpoint. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Jet (Run layers Solve Law Fields Laws Solvers factor assemble_forward assemble_backward
  factor_pos factor_le tilt fade maximum maximum_pos following Tame input next_weight)
open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}

variable (h : Actual.Jet.Stage l R β hc hκ hq hh D hN hs w r (n+1)
    (forcing hκ hq hc Y F V T (n+1)))
    (hb : ∀ s, Built hc hκ (hq s) u (w s) ξ (Y s) (F s) (V s) (T s))
    (hy : ∀ s, Actual.Jet.Built hc hκ (hq s) u (w₀ s) (Y s) (F s))

namespace Positive

include h hb

theorem forward (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∀ M > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, factor (u n) x ≤ M → ∀ i ≤ 2*R s,
        Source.Bound (q s i) k d (C*discount γ (i-R s)) (V s x (n+1) i) := by
  obtain ⟨j,t,_,h⟩ := h
  obtain ⟨d,hd,e,_,h⟩ := h k hk
  refine ⟨d,hd,fun γ hγ M hM => ?_⟩
  obtain ⟨g,hg,B,_,C₁,h₁,C₂,_,C₃,_,h⟩ := h γ hγ
  refine ⟨M*C₁,mul_pos hM h₁,?_⟩
  filter_upwards [h] with s hs' x hx i hi
  obtain ⟨ht,ht'⟩ := hs'
  have ha := LocalStep.forward (ht := ht) ht' (hb s) hk hd h₁ x i hi
  refine ha.mono le_rfl le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx h₁.le) (tilt hg.2.le _)
    (discount_pos _ _).le (mul_pos hM h₁).le

theorem backward :
    ∃ j t : ℕ, 2 ≤ j ∧ ∀ γ > (0:ℝ), ∀ M > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, factor (u n) x ≤ M → ∀ i ≤ 2*R s,
        Reverse.Cost (q s i) j t (C*discount γ (i-R s)) (T s x (n+1) i) := by
  obtain ⟨j,t,hj,h⟩ := h
  obtain ⟨d,_,e,_,h⟩ := h 2 le_rfl
  refine ⟨j,t,hj,fun γ hγ M hM => ?_⟩
  obtain ⟨g,hg,B,_,C₁,_,C₂,_,C₃,h₃,h⟩ := h γ hγ
  refine ⟨M*C₃,mul_pos hM h₃,?_⟩
  filter_upwards [h] with s hs' x hx i hi
  obtain ⟨ht,ht'⟩ := hs'
  have ha := LocalStep.backward (ht := ht) ht' (hb s) h₃ x i hi
  refine ha.mono (mul_pos (factor_pos _ _) (mul_pos h₃ (discount_pos _ _))).le le_rfl le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx h₃.le) (tilt hg.2.le _)
    (discount_pos _ _).le (mul_pos hM h₃).le

include hy in
theorem error [FiniteDimensional ℝ X] (hr : r ∈ Set.Ico (0:ℝ) 1) (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∀ M > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, factor (u n) x ≤ M → ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (q s i) = q s (i+1),
      Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
        (V s x (n+1) (i+1) - (advance (hh s i) (positive (hq s i) hκ) ht (V s x (n+1) i) +
          summed (q s (i+1)) (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) (n+1) i).1)) := by
  obtain ⟨j,t,_,h⟩ := h
  obtain ⟨d,hd,e,he,h⟩ := h k hk
  obtain ⟨c,hc',hf⟩ := fade hr
  obtain ⟨g,hg,B,_,C₁,_,C₂,h₂,C₃,_,h⟩ := h c hc'
  refine ⟨d,hd,c,hc',fun M hM => ⟨M*C₂+1,by positivity,?_⟩⟩
  filter_upwards [h] with s hs' x hx i hi hri hstep
  obtain ⟨ht,ht'⟩ := hs'
  have ha := LocalStep.error (ht := ht) ht' (hb s) (hy s) hk hd he h₂ hr.1 x i hi hstep
  refine ha.mono le_rfl le_rfl ?_
  rw [mul_assoc C₂,← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hx h₂).trans
    (le_add_of_nonneg_right zero_le_one)) (hf g hg.2 _ _ hri)
    (mul_nonneg (discount_pos _ _).le (pow_nonneg hr.1 _)) (by positivity)

end Positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
