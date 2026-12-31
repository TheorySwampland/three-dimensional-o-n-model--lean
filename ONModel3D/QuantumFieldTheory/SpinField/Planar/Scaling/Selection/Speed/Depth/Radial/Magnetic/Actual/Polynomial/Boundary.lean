module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Equation
import Mathlib.Tactic.Positivity

/-! Combine the exponentially small boundary contributions for a
fixed truncation, prior to choosing any logarithmic subinterval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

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
open Jet (Fields Laws Solvers)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

namespace Series

variable (h : Jet.Series l R β hc hκ hq hh D hN hs u w r Y F)

include h

theorem error (M : ℕ) (hM : 0 < M) (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (q s i) = q s (i+1),
      Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
        (residual (hh s i) (positive (hq s i) hκ) ht
          (field hκ (hq s) (Y s x) M t i) (field hκ (hq s) (Y s x) M t (i+1))
          (force hc hκ (hq s) (Y s x) (F s x) M t i).1) := by
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  choose d hd c hc' hf using fun n : Fin M => (h.stage n.val).error h.built h.rate k hk
  choose C hC hbound using fun n : Fin M => hf n _ (Jet.maximum_pos (u n.val))
  obtain ⟨a,_,ha⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_min_image univ c univ_nonempty
  refine ⟨d a,hd a,c b,hc' b,∑ n, C n,sum_pos (fun n _ => hC n) univ_nonempty,?_⟩
  have he := eventually_all.mpr fun n : Fin M =>
    ((field_converges h n.val).and (source_converges h n.val)).and (hbound n)

  filter_upwards [he] with s he x hx t ht i hi hii hv
  rw [forward (hh s i) hv (fun n hn =>
    ⟨(he ⟨n,hn⟩).1.1 x hx i hi.le,(he ⟨n,hn⟩).1.1 x hx (i+1) hi,
      (he ⟨n,hn⟩).1.2 x hx i hi⟩),sum_mul]
  refine Source.Bound.sum (by omega) (hd a) fun n hn => ?_
  have hu := ((he n).2 x (Jet.factor_le _ _ hx) i hi hii hv).scale (t^(n.val+1))
  refine hu.mono le_rfl (ha n hn) ?_
  rw [abs_of_nonneg (pow_nonneg ht.1 _)]
  have h₁ := mul_pos (hC n) (Real.exp_pos (-(c n*R s)))
  exact (mul_le_of_le_one_left h₁.le (pow_le_one₀ ht.1 ht.2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (hb n hn) (Nat.cast_nonneg _)))) (hC n).le)

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
