module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Estimate
import Mathlib.Tactic.Positivity

/-! The true moving series satisfies the full joint transfer estimate uniformly on the real unit ball. Both losses are exponentially small before the requested time discount. -/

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

set_option maxHeartbeats 1400000 in
theorem result (k r : ℕ) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
      ∀ {M : ℕ}, C ≤ (M:ℝ) → ∀ {I : Type} {d : Word A M → I}, Correction.Reveals d →
      let B := C*(1+(M:ℝ))^a*discount γ (i-R s)
      let E := B*(exp (-(c*R s)) + exp (-(c*M)))
      Sheet.Ready hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
        (fun n => layers hκ (hq s) (Y s x) n i)
        (fun n => layers hκ (hq s) (Y s x) n (i+1)) d k r E B := by
  obtain ⟨δ,hδ,α,hα,hy⟩ := inputs b k r
  obtain ⟨β,hβ,L,hL,hu⟩ := Sheet.result hν hp m k r hr hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hu
  obtain ⟨a,B,hB,hb⟩ := estimate hα hβ m k hL
  refine ⟨min α β,lt_min hα hβ,a,fun γ hγ => ?_⟩
  obtain ⟨V,hV,hv⟩ := hy (scale γ a) (scale_pos hγ a)
  have hV' := zero_lt_one.trans_le hV
  let C := (J:ℝ)+allowance B V a
  have ha : 0 < allowance B V a := by unfold allowance; positivity
  refine ⟨C,by unfold C;positivity,?_⟩
  filter_upwards [ht,ht',hv] with s h₁ h₂ h₃ x hx i hi hR M hM I d hd
  have hJM : J ≤ M := Nat.cast_le.mp ((le_add_of_nonneg_right ha.le).trans hM)
  have hv' := h₃ x hx i hi hR (h₁ i hi).push
  have hx' := hJ M hJM hc hκ (hq s) i (h₁ i hi) (h₂ i hi) (hh s (i+1))
    (Y s x) (F s x) (one_le_mul_of_one_le_of_one_le hV
      (discount_one (scale_pos hγ a).le _)) (mul_nonneg hV'.le (Real.exp_pos _).le) hv' hd
  obtain ⟨hb',he⟩ := hb γ hγ V hV ((i:ℤ)-R s) (R s) M
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show allowance B V a ≤ C from
      le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity : 0 ≤ (1+(M:ℝ))^a))
    (discount_pos γ ((i:ℤ)-R s)).le
  exact Sheet.Ready.mono _ _ _ hx'
    (he.trans (mul_le_mul_of_nonneg_right hc' (by positivity))) (hb'.trans hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
