module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Result
import Mathlib.Tactic.Positivity

/-! The two adjacent jets, their entire finite family of residuals and every unit direction have common admissible parameters. -/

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

theorem inputs (k r : ℕ) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i → ∀ ht : K.push (q s i) = q s (i+1),
        Sheet.Inputs hc hκ (hq s) i (hh s i) ht (Y s x) (F s x) k r d
          (C*discount γ (i-R s)) (C*exp (-(c*R s))) := by
  obtain ⟨d,hd,hf⟩ := forward b k _ (Sheet.order_two k r)
  obtain ⟨e,he,c,hc',B,hB,hg⟩ := deviation b k _ (Sheet.order_two k r)
  refine ⟨min d e,lt_min hd he,c,hc',fun γ hγ => ?_⟩
  obtain ⟨C,hC,ht⟩ := hf γ hγ
  have hC' := zero_lt_one.trans_le hC
  have hu : C ≤ C*exp γ := le_mul_of_one_le_right hC'.le (Real.one_le_exp hγ.le)
  refine ⟨C*exp γ+B,(hC.trans hu).trans (le_add_of_nonneg_right hB.le),?_⟩
  filter_upwards [ht,hg] with s hs hg x hx i hi hR ht n hn
  refine ⟨(hs x hx i hi.le n hn).mono le_rfl (min_le_left ..) ?_,
    (hs x hx (i+1) hi n hn).mono le_rfl (min_le_left ..) ?_,
    (hg x hx i hi hR ht n hn).mono le_rfl (min_le_right ..) ?_⟩
  · exact mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right hB.le))
      (discount_pos _ _).le
  · refine (mul_le_mul_of_nonneg_left (Meet.Green.discount_near (i := (i:ℤ)-R s)
      hγ.le (by omega)) hC'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (discount_pos _ _).le
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
