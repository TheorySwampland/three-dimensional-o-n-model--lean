module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Forward


/-! Uniform control of the forward transport defect through the finite jet. The decay exponent is independent of the subsequently chosen growth allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Green (discount discount_pos discount_one)
open Meet.Reading (positive Hilbert)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers layers factor_le maximum_pos)
open Update.Ring (Step)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k r : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)

include b

theorem deviation (k r : ℕ) (hr : 2 ≤ r) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (q s i) = q s (i+1), ∀ n < k,
      Source.Bound (q s (i+1)) r d (C*exp (-(c*R s)))
        (Y s x n (i+1) - (advance (hh s i) (positive (hq s i) hκ) ht (Y s x n i) +
          summed (q s (i+1)) (Jet.source hc hκ (hq s) (Y s x) (F s x) n i).1)) := by
  choose d hd c hC h using fun n => (b.stage n).error b.built b.rate r hr
  choose C hp hc' using fun n => h n _ (maximum_pos (u n))
  have hI : (range (k+1)).Nonempty := ⟨k,mem_range_succ_iff.mpr le_rfl⟩
  obtain ⟨a,_,ha⟩ := exists_min_image _ d hI
  obtain ⟨j,_,hj⟩ := exists_min_image _ c hI
  obtain ⟨w,_,hw⟩ := exists_max_image _ C hI
  refine ⟨d a,hd a,c j,hC j,C w,hp w,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun n _ => hc' n)]
    with s hv x hx i hi hR ht n hn
  have hn' := mem_range_succ_iff.mpr hn.le
  exact (hv n hn' x (factor_le _ _ hx) i hi hR ht).mono le_rfl (ha n hn')
    (mul_le_mul (hw n hn') (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (hj n hn') (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hp w).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
