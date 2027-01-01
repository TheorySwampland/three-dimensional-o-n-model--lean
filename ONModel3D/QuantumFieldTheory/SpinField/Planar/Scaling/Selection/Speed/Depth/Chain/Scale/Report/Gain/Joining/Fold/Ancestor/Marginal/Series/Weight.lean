module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Series.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Conditional
import Mathlib.Tactic.Positivity

/-! The direct density and every projected inverse have polynomial support cost and arbitrarily small growth away from the central time. -/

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

open WordJet.Refine (project)
open PowerSeries (constantCoeff)

include b

set_option maxHeartbeats 1100000 in
theorem weight (k r : ℕ) (hr : 0 < r) :
    ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s, ∀ M : ℕ,
      let B := C*(1+(M:ℝ))^a*discount γ (i-R s)
      let W := Marginal.weight (fun n => layers hκ (hq s) (Y s x) n i) M
      let p := table (q s i) (positive (hq s i) hκ) (box M)
      BoundedJet p k r B W ∧
        ∀ {I : Type} (d : Word A M → I), BoundedJet p k r B
          (fun y => (project univ p.mass d W y)⁻¹) := by
  let j := max 2 ((k+1)*((k+1)*r))
  obtain ⟨δ,hδ,hy⟩ := forward b k j (le_max_left ..)
  obtain ⟨a,B,hB,hb⟩ := Price.cost k 0
  refine ⟨a,fun γ hγ => ?_⟩
  obtain ⟨V,hV,hv⟩ := hy (scale γ a) (scale_pos hγ a)
  have hV' := zero_lt_one.trans_le hV
  refine ⟨B*V^a,by positivity,?_⟩
  filter_upwards [hv] with s hs x hx i hi M
  let D₀ := V*discount (scale γ a) (i-R s)
  have hD : 1 ≤ D₀ := one_le_mul_of_one_le_of_one_le hV
    (discount_one (scale_pos hγ a).le _)
  have hD' := zero_lt_one.trans_le hD
  have h₀ : Sheet.budget k (combine M 0) D₀ ≤ B * Price.size M D₀ ^ a := (hb M D₀ hD).2
  rw [show combine M 0 = M by simp [combine,width],Price.size,mul_pow,← mul_assoc] at h₀
  have h₁ := h₀.trans (amplitude hV hB hγ (i-R s) M a)
  have hp (t : ℕ) (h : 0 < t) (ht : t ≤ (k+1)*r) :=
    Correction.weight_bound (positive (hq s i) hκ) (hh s i) M h hδ hD'
      (k := k) (H := fun n => layers hκ (hq s) (Y s x) n i)
      (fun n hn => (hs x hx i hi n hn).mono
        (max_le_max le_rfl (Nat.mul_le_mul_left _ ht)) le_rfl le_rfl)
  refine ⟨(hp r hr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).mono
    ((Sheet.within k M hD').trans h₁),fun {I} d => ?_⟩
  exact (Correction.project_inverse d hr (weight_one _ M)
    (hp _ (by positivity) le_rfl)).mono ((Sheet.invert k M hD').trans h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Series
end
