module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Ready.Both
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the box spans the segment both errors decay at the same rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Ready

open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Marginal
open Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Green (discount discount_one)
open scoped Classical

open Filter Finset MeasureTheory NonGaussian Reference
open WordJet WordJet.Refine WordJet.Shield
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Reading (positive)
open Meet.Taylor (table)
open Jet (Fields Laws Solvers layers)
open Word.Arm (Sampling)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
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


theorem segment (k r : ℕ) (hr : 0 < r) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ L : ℕ, ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {t M z i n : ℕ}, z ≤ 1 → z+t ≤ R s → i < t → L ≤ M → t ≤ M → n ≤ M →
      let j := R s+z+i
      let B := C*(1+(M:ℝ))^a*exp (γ*t)
      Sheet.Ready hc (positive (hq s j) hκ) (positive (hq s (j+1)) hκ)
        (fun d => layers hκ (hq s) (Y s x) d j)
        (fun d => layers hκ (hq s) (Y s x) d (j+1))
        (Exterior.read (box (n/4)) : Word A M → _) k r (B*exp (-(c*t))) B := by
  obtain ⟨c,hc',a,ha⟩ := both b hν hp ht ht' k r hr
  refine ⟨c,hc',a,fun γ hγ => ?_⟩
  obtain ⟨C,hC,L,h⟩ := ha γ hγ
  have hp' := zero_lt_one.trans_le hC
  refine ⟨2*C,one_le_mul_of_one_le_of_one_le one_le_two hC,L,?_⟩
  filter_upwards [h] with s hv x hx t M z i n hz hR hi hM htM hn
  have h₁ := hv x hx hz hR hi hM hn
  have he : exp (-(c*M)) ≤ exp (-(c*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htM) hc'.le))
  refine Sheet.Ready.mono _ _ _ h₁ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (by positivity : 0 ≤ C*(1+(M:ℝ))^a*exp (γ*t))).trans_eq ?_
    ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hp'.le one_le_two) (by positivity)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Ready
end
