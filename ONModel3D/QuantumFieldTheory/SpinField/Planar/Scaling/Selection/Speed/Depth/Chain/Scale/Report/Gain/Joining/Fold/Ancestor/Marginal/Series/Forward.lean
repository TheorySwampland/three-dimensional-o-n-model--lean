module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Canon
import Mathlib.Tactic.Positivity

/-! Choose a common decay rate at a prescribed input moment, before fixing the permitted growth in the time coordinate. -/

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

theorem layer (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s, Decays (q s i) k d
        (C*discount γ (i-R s)) (layers hκ (hq s) (Y s x) n i) := by
  obtain ⟨d,hd,h⟩ := (b.stage n).forward b.built k hk
  refine ⟨d/2,half_pos hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ _ (maximum_pos (u n))
  have hf := Source.factor_pos hd
  refine ⟨1+Source.factor d*C,le_add_of_nonneg_right (by positivity),?_⟩
  filter_upwards [h] with s hv x hx i hi
  refine ((hv x (factor_le _ _ hx) i hi).canonical (positive (hq s i) hκ)
    (by omega) hd).mono (by omega) le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (discount_pos _ _).le

theorem forward (k r : ℕ) (hr : 2 ≤ r) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s, ∀ n < k, Decays (q s i) r d
        (C*discount γ (i-R s)) (layers hκ (hq s) (Y s x) n i) := by
  choose d hd h using fun n => layer b n r hr
  have hI : (range (k+1)).Nonempty := ⟨k,mem_range_succ_iff.mpr le_rfl⟩
  obtain ⟨a,_,ha⟩ := exists_min_image _ d hI
  refine ⟨d a,hd a,fun γ hγ => ?_⟩
  choose C hC hc' using fun n => h n γ hγ
  obtain ⟨j,_,hj⟩ := exists_max_image _ C hI
  refine ⟨C j,hC j,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun n _ => hc' n)]
    with s hv x hx i hi n hn
  have hn' := mem_range_succ_iff.mpr hn.le
  exact (hv n hn' x hx i hi).mono le_rfl (ha n hn')
    (mul_le_mul_of_nonneg_right (hj n hn') (discount_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
