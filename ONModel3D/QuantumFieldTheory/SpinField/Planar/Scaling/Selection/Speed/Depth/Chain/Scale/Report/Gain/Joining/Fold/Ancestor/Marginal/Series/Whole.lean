module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Result
import Mathlib.Tactic.Positivity

/-! A common time bound over the whole interval retaining the two distinct sources of exponential decay. -/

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

variable (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in l, ∀ i < 2*R s,
      Step ν hc (q s i) (q s (i+1)) (display hν).choose)

include b hν hp ht ht'

theorem whole (k r : ℕ) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
      ∀ {M : ℕ}, C ≤ (M:ℝ) → ∀ {I : Type} {d : Word A M → I}, Correction.Reveals d →
      let B := C*(1+(M:ℝ))^a*exp (γ*R s)
      let E := B*(exp (-(c*R s)) + exp (-(c*M)))
      Sheet.Ready hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
        (fun n => layers hκ (hq s) (Y s x) n i)
        (fun n => layers hκ (hq s) (Y s x) n (i+1)) d k r E B := by
  obtain ⟨c,hc',a,ha⟩ := result b hν hp ht ht' k r hr
  refine ⟨c,hc',a,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := ha γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hv x hx i hi hR M hM I d hd
  have he : discount γ (i-R s) ≤ exp (γ*R s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega : ((i:ℤ)-R s).natAbs ≤ R s)) hγ.le)
  have hg := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*(1+(M:ℝ))^a)
  exact Sheet.Ready.mono _ _ _ (hv x hx i hi hR hM hd)
    (mul_le_mul_of_nonneg_right hg (by positivity)) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
